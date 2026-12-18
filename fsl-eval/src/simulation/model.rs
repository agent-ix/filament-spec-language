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

mod admission_failure;
mod application;
pub(super) use admission_failure::fault;
use admission_failure::refused;
mod behaviours;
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
pub use crate::value::with_history_update_allocation_probe;
#[cfg(feature = "test-support")]
pub use contracts::operation_clause_probe;
mod diagnostic_frames;
mod finite_replay;
#[cfg(feature = "test-support")]
pub mod finite_replay_probe;
pub use finite_replay::FiniteReplayAdmissionError;
mod domain;
pub use domain::{finite_record_domain, FiniteRecordDomain};
#[cfg(test)]
mod environment_owner_tests;
#[cfg(test)]
mod origin_custody_tests;
pub(crate) use domain::values::metadata::NativeMetadataAdmission;
pub(crate) mod encode;
mod footprints;
pub(crate) use footprints::{universe::UniverseError, FootprintBuildError};
mod guard;
pub use guard::{guard_stop, GuardSite, GuardStop};
mod frames;
mod initial_domain;
mod input;
mod nested_shape;
pub mod plan_ledger;
mod plan_native;
/// Native timestamp constraints over the caller's exact zone representation.
pub mod plan_zone;
mod relation_input;
pub use input::{
    BodyReads, MeterFactory, ModelCheckInput, ModelEvaluator, ModelTerminal,
    ModelTerminalDeclaration, PackageModelInput, PackageRewards, PendingClauseForm,
    PendingPackageForm, PreparedTimedSource, ProbabilityPredicateInput, ProtocolDefinition,
    ProtocolNodeReadError, ReferenceBudget, StateClauseEntry, TaskProductSelection, TerminalWhen,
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
pub use operation_coverage::{
    model_operation_coverage, ModelCancelSource, ModelEnabledAt, ModelOperation,
    ModelOperationCase, ModelOperationCoverage, ModelOperationCoverageEntry,
    ModelOperationCoverageLimit, ModelOperationCoverageLimits, ModelOperationCoverageReason,
    ModelOperationCoverageReasonKind, ModelOperationCoverageStatus,
    ModelOperationCoverageSummaryStatus, ModelStoppedBy,
};
use packed::CanonicalModelSnapshot;
pub use packed::{PackedLayout, PackedModelSnapshot, PackedModelState};
mod model_based_test;
pub use model_based_test::{
    model_based_test_types_need_value_bits, read_clause, read_prepared_plan_clause,
    read_prepared_tick_plan_clause, run_model_based_state_invariant,
    run_model_based_state_invariant_with_value_bits, run_model_based_test,
    run_model_based_test_in_model, run_model_based_test_with_system,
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
    ModelKeyBudget, ModelKeyError, ModelKeyExpansionError, ModelKeyPurpose, ModelKeyResultBudget,
};

/// Retain canonical key bytes under the operation's existing resource controls.
/// The input `Vec` was admitted by its producer; this function charges the two
/// shared allocations made by `StateKey::from_canonical_bytes`.
///
/// # Errors
/// Returns the original model-key denial or cancellation result.
#[implements("FR-120-AC-42")]
pub fn from_canonical_bytes_with_budget(
    bytes: Vec<u8>,
    budget: &mut dyn ModelKeyBudget,
    cancel: &filament_exact::Cancel,
) -> Result<crate::simulation::StateKey, ModelKeyError> {
    use filament_exact::{IntegerDecimalBudget, Reservation};
    use std::alloc::Layout;
    use std::sync::atomic::AtomicUsize;

    let poll = || {
        cancel.poll();
        cancel
            .tripped()
            .map_or(Ok(()), |cause| Err(ModelKeyError::Cancelled(cause)))
    };
    let shared_layout = |payload: Layout| {
        Layout::new::<[AtomicUsize; 2]>()
            .extend(payload)
            .map(|(layout, _)| layout.pad_to_align().size())
            .map_err(|_| ModelKeyError::SizeOverflow)
    };
    poll()?;
    let byte_layout = Layout::array::<u8>(bytes.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
    let shared_bytes = shared_layout(byte_layout)?;
    let storage_layout = crate::simulation::StateKey::storage_layout();
    let shared_storage = shared_layout(storage_layout)?;
    let work = bytes
        .len()
        .checked_add(storage_layout.size())
        .and_then(|work| u64::try_from(work).ok())
        .ok_or(ModelKeyError::SizeOverflow)?;
    IntegerDecimalBudget::work(budget, work).map_err(|_| ModelKeyError::Denied)?;
    poll()?;
    Reservation::reserve(budget, shared_bytes).map_err(|_| ModelKeyError::Denied)?;
    poll()?;
    Reservation::reserve(budget, shared_storage).map_err(|_| ModelKeyError::Denied)?;
    poll()?;
    let key = crate::simulation::StateKey::from_canonical_bytes(bytes);
    poll()?;
    Ok(key)
}

pub(crate) mod probabilistic;
mod reference_bindings;
mod restore;
pub use restore::{
    ModelRestoreBudget, ModelRestoreError, ProbabilisticKeyBudgetAdapter,
    ProbabilisticRestoreBudgetAdapter,
};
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
    DiagnosticValueConstructor, StateOriginWritesBuilder, TypeArcBuilder,
};

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::semantic_incomplete::SemanticIncomplete;
use filament_canonical::Limits as CanonicalLimits;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationDeclaration;
use filament_checked::model::operation::OperationKey;
use filament_exact::{
    ClockPlaceReference, EffectiveId, Incomplete, Integer, IntegerDecimalBudget, IntegerInterval,
    Meter, NodeKey, ObjectReference, Refusal, Reservation, ReservationDenied, ScalarLimits,
    Undefined, UniverseId, Value, ValueType,
};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::diagnostic::Code;
use fsl_package_base::internal::emit_limit_values;
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AdmissionFailure, AdmissionRecord, AnchorKind, DocumentRef, ObservationLimits, SelectedAnchor,
};
use fsl_semantics::model::state::{StateField, StateModel};

use crate::model_subject::ModelInstance;
use crate::simulation::expansion::{Expansion, ExpansionLimit, ExpansionStop, StateFindings};
use crate::simulation::explore::{explore, Exploration, ExplorationLimits, TransitionSystem};
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::not_simulated::NotSimulated;
use crate::simulation::order::{
    expand_under, order_expansion, sorted_initial, Expanded, SuccessorOrder,
};
use crate::simulation::protocol::WeakAccessShape;
use crate::simulation::reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryGroup,
};
use crate::simulation::sample::{
    sample_request_observed_using, ObservedSample, ObserverDecision, SampleObservation,
    SampleRequest,
};
use crate::simulation::trace::{
    ReplayError, SampleProvenance, SimulationTraceStep, StopReason, Trace,
};
use fsl_foundation::QualifiedName;

struct UnmeteredModelKeyBudget;

impl Reservation for UnmeteredModelKeyBudget {
    fn reserve(&mut self, _bytes: usize) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

impl IntegerDecimalBudget for UnmeteredModelKeyBudget {
    fn work(&mut self, _units: u64) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

impl ModelKeyBudget for UnmeteredModelKeyBudget {
    fn integer(&mut self, _value: &Integer) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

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

/// The selected keys of a metered listing: each inspection and byte
/// comparison is charged, and capacity is reserved before it grows.
struct MeteredKeys<'k, 'b, 'm> {
    budget: &'b fsl_eval_kernel::policy_budget::Budget<'m, crate::automaton::PolicyStateError>,
    keys: Vec<&'k str>,
}

impl<'k> SelectedKeys<'k> for MeteredKeys<'k, '_, '_> {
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

pub(crate) use application::{
    DiagnosticOperationInputs, DiagnosticValueInputs, FirstApplication, Observed, OperationRef,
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
    run_value_bytes, typed_value_json, typed_value_json_with_enum_members, value_json, ModelKey,
    RunValueBudget, RunValueContext, SingleOwnerRunBudget,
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
pub use probabilistic::{
    draw_weights, same_rewards, same_values, Action, Draw, NotMarkov, ScheduledIdentity,
    TransitionId, UndecidedSuccessor, Unsteppable, WeightedStep,
};
pub use refine::{RowReading, StateObservation};
pub use state_predicate::PredicateReading;
pub use symbolic::{ParameterValues, ResultValues, SymbolicOperation, SymbolicSubject};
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
    sample_timed, sample_timed_from, sample_timed_race, step_rewards, weighted_plan_regions,
    AtOrigin, BehaviourLetters, BehaviourReading, ClockPlace, ClockValuation, DelayInterval,
    DelaySet, DelaySpan, GuardedStep, GuardedSteps, MoveRefusal, NativeWeightedPlanHistory,
    NativeWeightedPlanScenario, PlanRegionFailure, ScheduledWindow, TaskArrivalKind,
    TaskReleaseBinding, TaskTimingRow, TimeLock, TimedAdvance, TimedBehaviour, TimedPosition,
    TimedRace, TimedRaceDraw, TimedRaceStep, TimedRaceStop, TimedReading, TimedSample,
    TimedSampleStop, TimedSchedulerChoice, TimedSite, TimedState, TimedStop, TimedSubjectRefusal,
    TimedSystem, TimedTerminalClass, UndecidedReading, WindowStart, DEFAULT_MAX_CLOCKS,
};
pub(crate) use timed::{quiescent_end, tick_actions, workload_weight};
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

/// `resource_exhausted`/`insufficient-next-charge`: a candidate count, or an
/// evaluation meter, ran out (FR-120 "Post-states", "Contract clauses").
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
/// per-expansion candidate bound, the resolved evaluator settings and the emission
/// ceiling. Every request that runs a model subject carries this one view.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SubjectRunLimits {
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The resolved request setting `evaluation.live_occurrences`.
    pub evaluation_live_occurrences: u64,
    /// The resolved request setting `accounting.work_units`.
    pub accounting_work_units: u64,
    /// Existing scalar limits retained for current model operations.
    pub meter: ScalarLimits,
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
    pub provenance: Vec<crate::value::Provenance>,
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
    /// kernel meter denial.
    FamilyIncomplete(Box<SemanticIncomplete>),
    /// A charge was unavailable.
    Incomplete(Incomplete),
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
            | Self::Incomplete(_)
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
    pub fn allocation_stop(&self) -> Option<ExpansionStop> {
        match self {
            Self::Allocation { requested, .. } => Some(ExpansionStop::allocation(*requested)),
            _ => None,
        }
    }
    /// `resource_exhausted`/`insufficient-next-charge` for an incomplete
    /// evaluation; `None` otherwise.
    pub fn incomplete_code(&self) -> Option<CatalogCode> {
        matches!(self, Self::Incomplete(_)).then_some(EXHAUSTED)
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
            | Self::Incomplete(_)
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

fn model_findings_equal_with_funding(
    actual: &[ModelFinding],
    recorded: &[ModelFinding],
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
            ) => ac == bc && ao == bo && aa == ba && clause_outcomes_equal(ae, be, owner)?,
            (
                ModelFinding::ProtocolExpressionUndetermined {
                    node: an,
                    evaluation: ae,
                },
                ModelFinding::ProtocolExpressionUndetermined {
                    node: bn,
                    evaluation: be,
                },
            ) => an == bn && clause_outcomes_equal(ae, be, owner)?,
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
            ) => at == bt && ak == bk && ac == bc && clause_outcomes_equal(ae, be, owner)?,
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
) -> Result<bool, ModelFindingCompareFailure> {
    let mut owner = output_admission
        .lock()
        .map_err(|_| ModelFindingCompareFailure::OutputOwnerUnavailable)?;
    model_findings_equal_with_funding(actual, recorded, &mut owner)
}

#[implements("FSpec-FR-331-AC-87")]
fn model_traces_equal_for_request(
    actual: &ModelTrace,
    recorded: &ModelTrace,
    output_admission: &std::sync::Mutex<OutputAdmission>,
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
            || !model_findings_equal_with_funding(&actual.findings, &recorded.findings, &mut owner)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn clause_outcomes_equal(
    actual: &ClauseOutcome,
    recorded: &ClauseOutcome,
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
            fsl_foundation::runtime_value_path::semantic_incomplete_equal_with_funding(a, b, owner)
                .map_err(ModelFindingCompareFailure::SemanticIncomplete)?
        }
        (ClauseOutcome::Incomplete(a), ClauseOutcome::Incomplete(b)) => a == b,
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
    /// One effect per step, derived by replaying the trace.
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
) -> Result<ModelRunView<'s, 'a>, ModelShrinkError> {
    let mut view = ModelRunView::new(system, omitted);
    if let Some(root) = &context.root {
        let draw = trace
            .provenance
            .as_ref()
            .map(|p| (p.sampler.clone(), p.seed, p.trace));
        let (_, key) = system
            .state_key(root, identity_limits())
            .map_err(|e| ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(e)))?;
        let prescribed = match &context.draw {
            Some((_, seed, trace_index)) if system.initial_domain => initial_domain::draw(
                system,
                crate::simulation::ChoicePoint {
                    seed: *seed,
                    trace: *trace_index,
                    step: 0,
                    choice: 0,
                },
            )
            .map_err(|stop| {
                ModelShrinkError::NotSimulated(NotSimulated::native_construction(stop))
            })?
            .map(|state| system.state_key(&state, identity_limits()))
            .transpose()
            .map_err(|e| ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(e)))?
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
) -> Result<
    (),
    crate::simulation::trace::ReplayWithError<ModelTransition, ModelFindingCompareFailure>,
> {
    crate::simulation::trace::replay_under(
        view,
        trace,
        identity_limits(),
        view.system.successor_order(),
        |actual, recorded| {
            model_findings_equal_for_request(actual, recorded, &view.system.output_admission)
        },
    )
}

impl ModelSystem<'_> {
    fn successor_order(&self) -> SuccessorOrder<ModelSimState> {
        SuccessorOrder::checking(|left, right| left.provenance() == right.provenance())
    }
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
    pub domain: IntegerInterval,
    /// The boundary represented by `value`.
    pub kind: ModelBoundaryKind,
    /// The generated endpoint or adjacent refusal value.
    pub value: Integer,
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
struct Application {
    key: DeclarationKey,
    name: String,
    declaring: EffectiveId,
    declaration: OperationDeclaration,
    text: String,
}

/// A checked state clause, resolved for evaluation.
struct ClauseInfo {
    name: String,
    qualified: QualifiedName,
    identity: NodeKey,
    context: EffectiveId,
    operation: Option<(EffectiveId, String)>,
}

/// The package's state clauses by kind, each in ascending name order.
#[derive(Default)]
struct Clauses {
    invariants: Vec<ClauseInfo>,
    preconditions: Vec<ClauseInfo>,
    /// Borrowed by both footprint routes without allocating in the diagnostic walk.
    precondition_ids: Arc<BTreeSet<NodeKey>>,
    postconditions: Vec<ClauseInfo>,
}

/// One boundary of the native relation's ordered, gated invocation walk.
/// No expression meter is borrowed while the visitor is called.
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
    #[error("native candidate expansion stopped: {cause}", cause = .0.cause)]
    Expansion(ExpansionStop),
    /// The caller's original identity projection or funding stopped.
    #[error(transparent)]
    Identity(#[from] crate::automaton::PolicyStateError),
    /// Original package clause preparation refused before the result was read.
    #[error(transparent)]
    Preparation(#[from] PendingPackageForm),
    /// The operation contract could not pay its original next charge.
    #[error("native operation contract stopped at its evaluation allowance")]
    ContractAccounting(Incomplete),
    /// The native candidate walk encountered the original caller cancellation.
    #[error("native candidate evaluation was cancelled")]
    Cancelled(filament_exact::CancelCause),
}

impl From<ExpansionStop> for NativeCandidateError {
    fn from(original: ExpansionStop) -> Self {
        Self::Expansion(original)
    }
}

/// A probability system's structural admission failure or original scalar
/// stop while checking the rewards against its run allowance (FR-120).
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityAdmissionFailure {
    /// Original native construction stopped before a reward value existed.
    #[error("native probability construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// The ordinary structural or reward-sign admission failure.
    #[error("model admission failed: {0:?}")]
    Admission(AdmissionFailure),
    /// The owner's unchanged scalar stop while admitting a scoped reward.
    #[error("probability reward accounting stopped: {0:?}")]
    Evaluation(filament_exact::Incomplete),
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
    retained: Option<filament_exact::Meter>,
}

/// The exact original model owner of this native execution. The package arm
/// retains the Bare factory's observation authority with its admitted model.
enum AdmittedModel {
    Source(StateModel),
    Package(fsl_package_read::PreparedProtocolModel),
}

impl std::ops::Deref for AdmittedModel {
    type Target = StateModel;

    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Source(model) => model,
            Self::Package(prepared) => prepared.model(),
        }
    }
}

/// A whole-run evaluator binding for the checked operations reachable from a
/// model run. Package structure and metadata continue to come from
/// [`ModelEvaluator`]; this binding owns only the selected scalar backend,
/// and its prepared entries.
pub struct ModelEvaluatorBinding<'a> {
    package: &'a CheckedPackage,
    backend: filament_eval::ExecutionBackendChoice,
    prepared: Box<dyn crate::execution::PreparedEntries + 'a>,
    cancel: filament_exact::Cancel,
    call_limits: crate::execution::CallLimits,
}

/// Shared version of a prepared evaluator for backends that explicitly
/// guarantee their artifact is safe to share across workers.
pub struct SharedModelEvaluatorBinding<'a> {
    package: &'a CheckedPackage,
    backend: filament_eval::ExecutionBackendChoice,
    prepared: std::sync::Arc<dyn crate::execution::PreparedEntries + Send + Sync + 'a>,
    cancel: filament_exact::Cancel,
    call_limits: crate::execution::CallLimits,
}

/// Prepared scalar operations available to checked model walks through a
/// worker-local or explicitly shareable binding.
pub trait BoundScalarEvaluator {
    /// The checked package owning the prepared entries.
    fn package(&self) -> &CheckedPackage;

    /// The selected evaluator implementation.
    fn backend(&self) -> filament_eval::ExecutionBackendChoice;

    /// The request-owned session limits used for every selected clause call.
    fn call_limits(&self) -> &crate::execution::CallLimits;

    /// Evaluate one prepared state clause under the supplied accounting meter.
    fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure>;

    /// Evaluate one prepared expression under the route's original session limits.
    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure>;

    /// Evaluate a checked state-graph body through the selected interpreter.
    /// Other backends must reject this body form during preparation.
    fn evaluate_state_predicate(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedPredicateBody,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        over: Option<ObjectReference>,
        reference_bindings: Option<&ReferenceBindings>,
        _limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        let _ = (
            predicate,
            environment,
            over,
            reference_bindings,
            _limits,
            meter,
        );
        Err(filament_eval::CallFailure::Unsupported(
            filament_eval::UnsupportedEntry {
                backend: self.backend(),
                cause: filament_eval::UnsupportedCause::NotSupplied,
            },
        ))
    }

    /// Evaluate a keyed package predicate through its prepared root entry.
    fn evaluate_expression_root(
        &self,
        root: &filament_exact::NodeKey,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.evaluate_expression_root_bound(root, arguments, environment, limits, meter, cancel)
    }

    /// Binding-specific dispatch for root-keyed checked expressions.
    fn evaluate_expression_root_bound(
        &self,
        _root: &filament_exact::NodeKey,
        _arguments: &[filament_exact::Value],
        _environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        _limits: &crate::execution::CallLimits,
        _meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(filament_eval::CallFailure::Cancelled(cause));
        }
        Err(filament_eval::CallFailure::Unsupported(
            filament_eval::UnsupportedEntry {
                backend: self.backend(),
                cause: filament_eval::UnsupportedCause::NotSupplied,
            },
        ))
    }
}

/// A capability refusal found before a model run starts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelEvaluatorBindingRefusal {
    /// Bare package inputs are outside FR-294's checked execution seam.
    BarePackageInput,
    /// The requested backend was not supplied by the route.
    BackendNotSupplied(filament_eval::UnsupportedEntry),
    /// A reachable checked entry is not implemented by this backend.
    UnsupportedEntry(
        crate::execution::EntrySelection,
        filament_eval::UnsupportedEntry,
    ),
    /// A non-interpreter backend requires a keyed checked expression root.
    ExpressionRootUnavailable(crate::execution::EntrySelection),
}

/// A capability refusal or terminal preparation stop for one checked model.
#[derive(Debug)]
pub enum ModelEvaluatorBindingFailure {
    /// Eligible for the caller-selected alternate during whole-run preflight.
    Refused(ModelEvaluatorBindingRefusal),
    /// A prepare limit, cancellation, or invariant fault; never fallback.
    Preparation(crate::execution::PrepareFailure),
    /// Model admission is terminal and cannot select an alternate evaluator.
    Admission(AdmissionFailure),
}

impl<'a> ModelEvaluatorBinding<'a> {
    /// Prepare a source form for a model run. Bare package inputs receive a
    /// typed eligible refusal before any preparation begins.
    #[implements("FR-1054-AC-1", "FR-1054-AC-3")]
    pub fn prepare_source(
        source: ModelEvaluationSource<'a>,
        backend: filament_eval::ExecutionBackendChoice,
        entries: &[crate::execution::EntrySelection],
        backends: &crate::execution::SuppliedBackends<'_>,
        limits: &crate::execution::PrepareLimits,
        call_limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        match source {
            ModelEvaluationSource::Checked(package) => {
                Self::prepare(package, backend, entries, backends, limits, call_limits, cancel)
            }
            ModelEvaluationSource::Bare(_) => Err(ModelEvaluatorBindingFailure::Refused(
                ModelEvaluatorBindingRefusal::BarePackageInput,
            )),
        }
    }

    /// Prepare the complete reachable model entry set on the requested
    /// backend.
    ///
    /// Call this for every checked package in a route's whole-run preflight;
    /// retain none of the returned bindings unless every package is ready.
    #[implements("FR-1054-AC-1", "FR-1054-AC-3")]
    pub fn prepare(
        package: &'a CheckedPackage,
        backend: filament_eval::ExecutionBackendChoice,
        entries: &[crate::execution::EntrySelection],
        backends: &crate::execution::SuppliedBackends<'_>,
        limits: &crate::execution::PrepareLimits,
        call_limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        use crate::execution::{ExecutionBackend, Interpreter};

        if backend != filament_eval::ExecutionBackendChoice::Interpreter
            && entries.iter().any(|entry| {
                matches!(
                    entry,
                    crate::execution::EntrySelection::Expression { root: None }
                )
            })
        {
            return Err(ModelEvaluatorBindingFailure::Refused(
                ModelEvaluatorBindingRefusal::ExpressionRootUnavailable(
                    entries
                        .iter()
                        .find(|entry| {
                            matches!(
                                entry,
                                crate::execution::EntrySelection::Expression { root: None }
                            )
                        })
                        .expect("matching entry exists")
                        .clone(),
                ),
            ));
        }

        let prepared: Box<dyn crate::execution::PreparedEntries + 'a> =
            if backend == filament_eval::ExecutionBackendChoice::Interpreter {
                Interpreter
                    .prepare(package, entries, limits, cancel)
                    .map(Box::new)
                    .map_err(map_binding_preparation_failure)?
            } else {
                let implementation = backends
                    .member(backend)
                    .map_err(|unsupported| {
                        ModelEvaluatorBindingFailure::Refused(
                            ModelEvaluatorBindingRefusal::BackendNotSupplied(unsupported),
                        )
                    })?
                    .expect("non-interpreter choice has a supplied backend");
                implementation
                    .prepare_entries(package, entries, limits, cancel)
                    .map_err(map_binding_preparation_failure)?
            };

        if let Some((entry, unsupported)) = prepared
            .unsupported()
            .iter()
            .find(|(entry, _)| entries.contains(entry))
        {
            return Err(ModelEvaluatorBindingFailure::Refused(
                ModelEvaluatorBindingRefusal::UnsupportedEntry(entry.clone(), unsupported.clone()),
            ));
        }

        if backend != filament_eval::ExecutionBackendChoice::Interpreter {
            if let Some(entry @ crate::execution::EntrySelection::Expression { root: Some(_) }) =
                entries.iter().find(|entry| {
                    matches!(entry, crate::execution::EntrySelection::Expression { root: Some(root) } if !prepared.supports_expression_root(root))
                })
            {
                return Err(ModelEvaluatorBindingFailure::Refused(
                    ModelEvaluatorBindingRefusal::UnsupportedEntry(
                        entry.clone(),
                        filament_eval::UnsupportedEntry {
                            backend,
                            cause: filament_eval::UnsupportedCause::NotSupplied,
                        },
                    ),
                ));
            }
        }

        Ok(Self {
            package,
            backend,
            prepared,
            cancel: cancel.clone(),
            call_limits: *call_limits,
        })
    }

    /// The checked source package whose entries were prepared.
    #[must_use]
    pub fn package(&self) -> &'a CheckedPackage {
        self.package
    }

    /// The selected scalar evaluator.
    #[must_use]
    pub const fn backend(&self) -> filament_eval::ExecutionBackendChoice {
        self.backend
    }

    /// Invoke a prepared state clause.
    #[implements("FR-1054-AC-1")]
    pub fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared
            .evaluate(clause, observations, &self.call_limits, meter, &self.cancel)
    }

    /// Invoke a prepared function through the selected backend.
    #[implements("FR-1054-AC-1")]
    pub fn call(
        &self,
        request: crate::execution::PreparedCall<'_>,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared.call(request)
    }

    /// Evaluate a prepared checked expression through the selected backend.
    #[implements("FR-1054-AC-1")]
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared
            .evaluate_expression(expression, arguments, environment, limits, meter, cancel)
    }
}

impl<'a> SharedModelEvaluatorBinding<'a> {
    /// Prepare one artifact when the selected backend explicitly supports
    /// sharing it safely across every worker.
    #[implements("FR-1054-AC-2")]
    pub fn prepare(
        package: &'a CheckedPackage,
        backend: filament_eval::ExecutionBackendChoice,
        entries: &[crate::execution::EntrySelection],
        backends: &crate::execution::SuppliedBackends<'_>,
        limits: &crate::execution::PrepareLimits,
        call_limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, ModelEvaluatorBindingFailure> {
        use crate::execution::{ExecutionBackend, Interpreter};

        if backend != filament_eval::ExecutionBackendChoice::Interpreter
            && entries.iter().any(|entry| {
                matches!(
                    entry,
                    crate::execution::EntrySelection::Expression { root: None }
                )
            })
        {
            let entry = entries
                .iter()
                .find(|entry| {
                    matches!(
                        entry,
                        crate::execution::EntrySelection::Expression { root: None }
                    )
                })
                .expect("matching entry exists")
                .clone();
            return Err(ModelEvaluatorBindingFailure::Refused(
                ModelEvaluatorBindingRefusal::ExpressionRootUnavailable(entry),
            ));
        }

        let prepared = if backend == filament_eval::ExecutionBackendChoice::Interpreter {
            Interpreter
                .prepare_shared(package, entries, limits, cancel)
                .map_err(map_binding_preparation_failure)?
        } else {
            let implementation = backends
                .member(backend)
                .map_err(|unsupported| {
                    ModelEvaluatorBindingFailure::Refused(
                        ModelEvaluatorBindingRefusal::BackendNotSupplied(unsupported),
                    )
                })?
                .expect("non-interpreter choice has a supplied backend");
            if !implementation.supports_shared_preparation() {
                return Ok(None);
            }
            implementation
                .prepare_entries_shared(package, entries, limits, cancel)
                .map_err(map_binding_preparation_failure)?
        };
        let Some(prepared) = prepared else {
            return Ok(None);
        };
        if let Some((entry, unsupported)) = prepared
            .unsupported()
            .iter()
            .find(|(entry, _)| entries.contains(entry))
        {
            return Err(ModelEvaluatorBindingFailure::Refused(
                ModelEvaluatorBindingRefusal::UnsupportedEntry(entry.clone(), unsupported.clone()),
            ));
        }
        if backend != filament_eval::ExecutionBackendChoice::Interpreter {
            if let Some(entry @ crate::execution::EntrySelection::Expression { root: Some(_) }) =
                entries.iter().find(|entry| {
                    matches!(entry, crate::execution::EntrySelection::Expression { root: Some(root) } if !prepared.supports_expression_root(root))
                })
            {
                return Err(ModelEvaluatorBindingFailure::Refused(
                    ModelEvaluatorBindingRefusal::UnsupportedEntry(
                        entry.clone(),
                        filament_eval::UnsupportedEntry {
                            backend,
                            cause: filament_eval::UnsupportedCause::NotSupplied,
                        },
                    ),
                ));
            }
        }
        Ok(Some(Self {
            package,
            backend,
            prepared,
            cancel: cancel.clone(),
            call_limits: *call_limits,
        }))
    }

    /// The package prepared by this shareable artifact.
    #[must_use]
    pub fn package(&self) -> &'a CheckedPackage {
        self.package
    }

    /// Invoke a prepared state clause.
    #[implements("FR-1054-AC-1")]
    pub fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared
            .evaluate(clause, observations, &self.call_limits, meter, &self.cancel)
    }
}

impl BoundScalarEvaluator for ModelEvaluatorBinding<'_> {
    fn package(&self) -> &CheckedPackage {
        ModelEvaluatorBinding::package(self)
    }

    fn backend(&self) -> filament_eval::ExecutionBackendChoice {
        ModelEvaluatorBinding::backend(self)
    }

    fn call_limits(&self) -> &crate::execution::CallLimits {
        &self.call_limits
    }

    fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        ModelEvaluatorBinding::evaluate_clause(self, clause, observations, meter)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        ModelEvaluatorBinding::evaluate_expression(
            self,
            expression,
            arguments,
            environment,
            limits,
            meter,
            cancel,
        )
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedPredicateBody,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        over: Option<ObjectReference>,
        reference_bindings: Option<&ReferenceBindings>,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared.evaluate_state_predicate(
            self.backend,
            predicate,
            environment,
            over,
            reference_bindings,
            limits,
            meter,
            &self.cancel,
        )
    }

    fn evaluate_expression_root_bound(
        &self,
        root: &filament_exact::NodeKey,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared.evaluate_expression_root(
            self.backend,
            root,
            arguments,
            environment,
            limits,
            meter,
            cancel,
        )
    }
}

impl BoundScalarEvaluator for SharedModelEvaluatorBinding<'_> {
    fn package(&self) -> &CheckedPackage {
        SharedModelEvaluatorBinding::package(self)
    }

    fn backend(&self) -> filament_eval::ExecutionBackendChoice {
        self.backend
    }

    fn call_limits(&self) -> &crate::execution::CallLimits {
        &self.call_limits
    }

    fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        SharedModelEvaluatorBinding::evaluate_clause(self, clause, observations, meter)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared
            .evaluate_expression(expression, arguments, environment, limits, meter, cancel)
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedPredicateBody,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        over: Option<ObjectReference>,
        reference_bindings: Option<&ReferenceBindings>,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared.evaluate_state_predicate(
            self.backend,
            predicate,
            environment,
            over,
            reference_bindings,
            limits,
            meter,
            &self.cancel,
        )
    }

    fn evaluate_expression_root_bound(
        &self,
        root: &filament_exact::NodeKey,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.prepared.evaluate_expression_root(
            self.backend,
            root,
            arguments,
            environment,
            limits,
            meter,
            cancel,
        )
    }
}

impl<T: BoundScalarEvaluator + ?Sized> BoundScalarEvaluator for std::rc::Rc<T> {
    fn package(&self) -> &CheckedPackage {
        self.as_ref().package()
    }

    fn backend(&self) -> filament_eval::ExecutionBackendChoice {
        self.as_ref().backend()
    }

    fn call_limits(&self) -> &crate::execution::CallLimits {
        self.as_ref().call_limits()
    }

    fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_clause(clause, observations, meter)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref()
            .evaluate_expression(expression, arguments, environment, limits, meter, cancel)
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedPredicateBody,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        over: Option<ObjectReference>,
        reference_bindings: Option<&ReferenceBindings>,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_state_predicate(
            predicate,
            environment,
            over,
            reference_bindings,
            limits,
            meter,
        )
    }

    fn evaluate_expression_root_bound(
        &self,
        root: &filament_exact::NodeKey,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_expression_root_bound(
            root,
            arguments,
            environment,
            limits,
            meter,
            cancel,
        )
    }
}

impl<T: BoundScalarEvaluator + ?Sized> BoundScalarEvaluator for std::sync::Arc<T> {
    fn package(&self) -> &CheckedPackage {
        self.as_ref().package()
    }

    fn backend(&self) -> filament_eval::ExecutionBackendChoice {
        self.as_ref().backend()
    }

    fn call_limits(&self) -> &crate::execution::CallLimits {
        self.as_ref().call_limits()
    }

    fn evaluate_clause(
        &self,
        clause: &fsl_foundation::QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_clause(clause, observations, meter)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref()
            .evaluate_expression(expression, arguments, environment, limits, meter, cancel)
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedPredicateBody,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        over: Option<ObjectReference>,
        reference_bindings: Option<&ReferenceBindings>,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_state_predicate(
            predicate,
            environment,
            over,
            reference_bindings,
            limits,
            meter,
        )
    }

    fn evaluate_expression_root_bound(
        &self,
        root: &filament_exact::NodeKey,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &crate::execution::CallLimits,
        meter: &mut filament_exact::Meter,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        self.as_ref().evaluate_expression_root_bound(
            root,
            arguments,
            environment,
            limits,
            meter,
            cancel,
        )
    }
}

/// The source representation from which an EN-1 model evaluator would read.
#[derive(Clone, Copy)]
pub enum ModelEvaluationSource<'a> {
    /// A source checked by S4 and admitted by the FR-294 backend seam.
    Checked(&'a CheckedPackage),
    /// A package-read source with no CheckedPackage execution authority.
    Bare(&'a fsl_package_read::BarePackage<'a>),
}

fn map_binding_preparation_failure(
    failure: crate::execution::PrepareFailure,
) -> ModelEvaluatorBindingFailure {
    ModelEvaluatorBindingFailure::Preparation(failure)
}

/// FR-120 transition system for exploring one checked package's state family.
pub struct ModelSystem<'a> {
    identity: IdentityLimits,
    /// Original constructor inputs for an independently scoped probability worker.
    worker_request: ModelSimulationRequest<'a>,
    /// One cumulative owner across every sampled and rebuilt trace of this request.
    output_admission: std::sync::Mutex<OutputAdmission>,
    worker_selections: Vec<filament_checked::model::domain_package::DomainPackageRef>,
    worker_other_populations: Option<Vec<fsl_semantics::model::state::StatePopulation>>,
    worker_initial_set: InitialSet,
    /// The identity of the one domain package this system is over, when it
    /// is over one (FR-140's `WrongSystem` check reads it).
    over: Option<String>,
    types: &'a TypeEnvironment,
    operations: &'a filament_checked::model::operation::OperationTable,
    /// What the system reads of its package; its `terminal` declarations
    /// (FR-411) resolved when the system was built.
    input: ModelCheckInput<'a>,
    model: AdmittedModel,
    /// Original package input validated by the constructor's native ownership
    /// check. Both the input and model remain private and immutable afterward.
    original_package_owner: Option<&'a PackageModelInput<'a>>,
    universes: BTreeMap<DeclarationKey, Vec<String>>,
    /// The clock-reference candidates of this model universe, built on first
    /// use for each distinct set of exploration selector maxima.
    clock_candidates: ClockCandidateCache,
    /// The initial documents' states, before any clock range.
    initial_base: Vec<ModelSimState>,
    /// No supplied initial state: range every field over its active domain.
    initial_domain: bool,
    /// The clock-collection and presence-bit ranges each initial state takes
    /// every combination of; the combinations are generated on demand.
    initial_stages: Vec<InitialStage>,
    #[cfg(feature = "test-support")]
    generated_initial: std::sync::atomic::AtomicU64,
    /// The generated initial states, built by the first caller that needs a
    /// slice or an index; [`TransitionSystem::initial_iter`] never builds it.
    initial_all: std::sync::OnceLock<Vec<ModelSimState>>,
    /// Serializes fallible cache construction; only complete states enter
    /// `initial_all`, so a native allocation failure can be retried.
    initial_generation: std::sync::Mutex<()>,
    /// The ORIGINAL first state consumed by protocol access prechecks. Its
    /// generator result moves here once; source/package classifiers borrow the
    /// same admission and post-settlement diagnostics may retain that authority
    /// on their own allowance. This field is not a runtime state/key component.
    precheck_observation: std::sync::OnceLock<Option<ModelSimState>>,
    /// Serializes the original fallible first pull; only success is published.
    precheck_generation: std::sync::Mutex<()>,
    /// The SAME first precheck state's native O, moved at its original first
    /// walk synthesis and borrowed thereafter. Its admission failure remains
    /// original too. This is prepared-owner storage, never a runtime/key field.
    /// Exact original facts moved from a paid O construction. Ordinary O
    /// keeps its original lower facts cache; no universe is reconstructed.
    precheck_native_facts: std::sync::OnceLock<fsl_semantics::model::observation::ModelFacts>,
    precheck_native_observation: std::sync::OnceLock<
        Result<fsl_semantics::model::observation::Observation, AdmissionFailure>,
    >,
    /// The checked finite scalar layout, or `None` when this model requires
    /// canonical-key fallback.
    packed_layout: std::sync::OnceLock<Option<std::sync::Arc<PackedLayout>>>,
    /// FR-1000: subject-specific resolutions for checked reference literals.
    reference_bindings: ReferenceBindings,
    /// FR-125 "Instancing": the type of the member record the initial states
    /// admit for each (universe, key) that has one type across them.
    admitted_types: AdmittedTypes,
    /// The keys whose member records have two or more types. A claim refuses
    /// one only where its `over` type overlaps the populations of two of its
    /// types, after its extent and initial-state checks (FR-125).
    split_identities: SplitIdentities,
    clauses: Clauses,
    applications: BTreeMap<EffectiveId, Vec<Application>>,
    fields: BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
    populations: Vec<fsl_semantics::model::state::StatePopulation>,
    limits: ExpansionLimits,
    meter: ScalarLimits,
    probability_work: Option<filament_exact::WorkScope>,
    /// Finite replay only. Retain the original charge behind an expansion stop.
    replay_denial: Option<std::sync::OnceLock<Incomplete>>,
    probability_cancel: Option<filament_exact::Cancel>,
    diagnostic_budget: Option<DiagnosticAccounting>,
    probability_admission: std::sync::Mutex<Option<filament_exact::WorkScopeAdmission>>,
    shared_meter: std::sync::Arc<std::sync::Mutex<filament_exact::Meter>>,
    shared_accounting: std::sync::atomic::AtomicBool,
    plan_evaluation_epoch: std::sync::atomic::AtomicU64,
    shared_limits: std::sync::Mutex<ScalarLimits>,
    request_cancel: std::sync::Mutex<Option<filament_exact::Cancel>>,
    footprints: footprints::FootprintCache,
    /// [`Self::universe_declaring`] per field, computed once.
    declaring: std::sync::Mutex<BTreeMap<DeclarationKey, Option<Vec<ObjectReference>>>>,
    /// The map-key names of the run's state keys: see
    /// [`encode::KeyNames`].
    key_names: encode::KeyNames,
    /// The active FR-190 size bound, zero when no size-bounded roots are
    /// admitted for this system call.
    max_value_bits: std::sync::atomic::AtomicU8,
    /// Admit exact singleton bounded quantities during a state tester run.
    tester_quantities: std::sync::atomic::AtomicBool,
    /// EN-1's explicit integer-range proof bounds, keyed by the same root
    /// identity FR-331 uses for the subject's unbounded extent.
    proof_integer_ranges: BTreeMap<DomainKey, IntegerInterval>,
    /// FR-752: value-bound cuts observed while building this run's successors.
    value_bound_cuts: std::sync::Mutex<Vec<ModelBasedValueBoundCut>>,
    /// The transitions whose application was cut, in the order met, while a
    /// first-cut search is capturing them.
    cut_capture: std::sync::Mutex<Option<Vec<ModelTransition>>>,
    /// The canonical writer of this system's keys, with the identities it
    /// has already encoded.
    canonical: encode::Canonicalizer,
    transition_keys: std::sync::Mutex<TransitionKeys>,
    symmetry_populations: symmetry::PreparedPopulations,
    #[cfg(feature = "test-support")]
    canonical_encodes: std::sync::atomic::AtomicU64,
    /// FR-185's random parameters and rewards, as FR-187 reads them.
    probabilistic: probabilistic::Tables,
    /// FSpec FR-154's unit bounds on fields, each an invariant of every
    /// state, in ascending constraint order.
    member_bounds: Vec<fsl_semantics::model::state::MemberBound>,
    /// Each record's slots in declaration order, for its enumerated domain
    /// (FR-120, FR-215).
    pub(crate) record_orders: domain::RecordOrders,
    clock_size_record_orders: BTreeMap<filament_exact::NodeKey, Vec<String>>,
    tuple_positions: BTreeMap<filament_exact::NodeKey, Vec<Option<usize>>>,
    /// The element-count members of the pure-clock collections (FR-230
    /// "Initial element count"): each object type holding one, the member,
    /// and the collection's `min` and `max` (`None` with no declared
    /// maximum).
    pub(crate) clock_counts: Vec<ClockCount>,
    nested_counts: Vec<nested_shape::Rows>,
    clock_size_places: Vec<clock_size::SelectedPlace<'a>>,
    /// The presence-bit members of the `Option<Clock>` fields (FR-230
    /// "Presence bit"): each object type holding one and the member.
    pub(crate) clock_bits: Vec<(DeclarationKey, StateField)>,
    /// Whether FR-120's bound check admits the system ([`Self::bounded`]),
    /// found once.
    bounded: std::sync::OnceLock<bool>,
}

/// One model transition expansion, shared with the model-probability layer.
pub(super) type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;

/// A worker-local model system whose checked scalar calls use one prepared
/// whole-run evaluator binding. The underlying [`ModelSystem`] remains
/// thread-safe for the legacy interpreter routes.
pub struct BoundModelSystem<'a, Binding = std::rc::Rc<ModelEvaluatorBinding<'a>>> {
    system: std::sync::Arc<ModelSystem<'a>>,
    binding: Binding,
}

/// A model system that can execute checked scalar operations for an EN-1 run.
///
/// Implementations keep backend preparation local to the route that owns it;
/// the ordinary `ModelSystem` remains the metadata and admission source.
pub trait ExecutionModelSystem<'a>:
    crate::simulation::TransitionSystem<
    State = ModelSimState,
    TransitionId = ModelTransition,
    Finding = ModelFinding,
>
{
    /// The admitted model metadata shared by the execution view.
    fn model_system(&self) -> &ModelSystem<'a>;

    /// Consume this execution view and retain its structural model metadata
    /// after the run has finished using any worker-local evaluator binding.
    fn into_shared_model_system(self) -> std::sync::Arc<ModelSystem<'a>>
    where
        Self: Sized;

    /// Expand one state using this run's selected checked evaluator.
    fn successors_for_execution(
        &self,
        state: &ModelSimState,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop>;

    /// Expand with the caller's live cancellation handle, preserving the
    /// ordinary model-walk expansion semantics through the selected binding.
    fn successors_for_execution_with_cancel(
        &self,
        state: &ModelSimState,
        cancel: &filament_exact::Cancel,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop>;

    /// Read state-graph predicates through this run's selected evaluator.
    fn state_graph_predicates_for_execution(
        &self,
        state: &ModelSimState,
        predicates: &[(
            &filament_checked::model::state_graph::CheckedStateGraphClaim,
            filament_checked::model::state_graph::PredicateRole,
            Option<&ObjectReference>,
        )],
        cancel: &filament_exact::Cancel,
        limits: &crate::execution::CallLimits,
    ) -> Result<Vec<PredicateReading>, ExpansionStop>;

    /// Classify a terminal state through this run's selected evaluator.
    fn terminal_class_for_execution(
        &self,
        state: &ModelSimState,
        has_successor: bool,
        limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<crate::simulation::model::TerminalClass, ExpansionStop>;

    /// Bind a model-check letter reader to this run's prepared evaluator.
    /// `None` leaves the caller's existing interpreter reader in place.
    fn bind_letters<'s>(
        &'s self,
        letters: &'s dyn crate::model_subject::ModelLetters,
        limits: crate::execution::CallLimits,
        cancel: &'s filament_exact::Cancel,
    ) -> Result<
        Option<Box<dyn crate::model_subject::ModelLetters + 's>>,
        filament_eval::UnsupportedEntry,
    >;
}

impl<'a> BoundModelSystem<'a> {
    /// Admit a model and bind the prepared evaluator to its exact source.
    #[implements("FR-1054-AC-1")]
    pub fn new_with_evaluator_binding(
        request: ModelSimulationRequest<'a>,
        binding: ModelEvaluatorBinding<'a>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        Self::from_system(
            ModelSystem::new(request).map_err(ModelEvaluatorBindingFailure::Admission)?,
            std::rc::Rc::new(binding),
        )
    }

    /// Construct a bound system while narrowing its input to read identities.
    #[implements("FR-1054-AC-1")]
    pub fn new_over_read_identities_with_evaluator_binding(
        request: ModelSimulationRequest<'a>,
        binding: ModelEvaluatorBinding<'a>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        Self::from_system(
            ModelSystem::new_over_read_identities(request)
                .map_err(ModelEvaluatorBindingFailure::Admission)?,
            std::rc::Rc::new(binding),
        )
    }

    /// Construct the selected model identity with the worker-local binding.
    #[implements("FR-1054-AC-1")]
    pub fn for_model_identity_with_evaluator_binding(
        request: ModelSimulationRequest<'a>,
        identity: &str,
        binding: ModelEvaluatorBinding<'a>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        Self::from_system(
            ModelSystem::for_model_identity(request, identity)
                .map_err(ModelEvaluatorBindingFailure::Admission)?,
            std::rc::Rc::new(binding),
        )
    }

    /// Attach the selected evaluator to an already admitted worker model.
    /// This checks the exact checked source identity without repeating model
    /// admission, work-scope setup, or reward accounting.
    #[implements("FR-1054-AC-1")]
    pub fn from_admitted(
        system: ModelSystem<'a>,
        binding: ModelEvaluatorBinding<'a>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        Self::from_system(system, std::rc::Rc::new(binding))
    }

    fn from_system(
        system: ModelSystem<'a>,
        binding: std::rc::Rc<ModelEvaluatorBinding<'a>>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        let package = system.input.source_package().ok_or_else(|| {
            ModelEvaluatorBindingFailure::Refused(ModelEvaluatorBindingRefusal::BarePackageInput)
        })?;
        if !std::ptr::eq(package, binding.package()) {
            return Err(ModelEvaluatorBindingFailure::Preparation(
                crate::execution::PrepareFailure::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "execution",
                        "model-evaluator-binding-source-matches-model-system",
                    ),
                ),
            ));
        }
        Ok(Self {
            system: std::sync::Arc::new(system),
            binding,
        })
    }

    /// Bind one worker-local prepared evaluator to a structural model shared
    /// by the complete worker cohort.
    #[implements("FR-1054-AC-2")]
    pub fn from_shared(
        system: std::sync::Arc<ModelSystem<'a>>,
        binding: ModelEvaluatorBinding<'a>,
    ) -> Result<Self, ModelEvaluatorBindingFailure> {
        let package = system.input.source_package().ok_or_else(|| {
            ModelEvaluatorBindingFailure::Refused(ModelEvaluatorBindingRefusal::BarePackageInput)
        })?;
        if !std::ptr::eq(package, binding.package()) {
            return Err(ModelEvaluatorBindingFailure::Preparation(
                crate::execution::PrepareFailure::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "execution",
                        "model-evaluator-binding-source-matches-model-system",
                    ),
                ),
            ));
        }
        Ok(Self {
            system,
            binding: std::rc::Rc::new(binding),
        })
    }
}

impl<'a, Binding: BoundScalarEvaluator> BoundModelSystem<'a, Binding> {
    /// Attach a shareable prepared binding to an already admitted worker
    /// model. This performs no model admission or accounting work.
    #[implements("FR-1054-AC-2")]
    pub fn from_shared_admitted(
        system: std::sync::Arc<ModelSystem<'a>>,
        binding: std::sync::Arc<SharedModelEvaluatorBinding<'a>>,
    ) -> Result<
        BoundModelSystem<'a, std::sync::Arc<SharedModelEvaluatorBinding<'a>>>,
        ModelEvaluatorBindingFailure,
    > {
        let package = system.input.source_package().ok_or_else(|| {
            ModelEvaluatorBindingFailure::Refused(ModelEvaluatorBindingRefusal::BarePackageInput)
        })?;
        if !std::ptr::eq(package, binding.package()) {
            return Err(ModelEvaluatorBindingFailure::Preparation(
                crate::execution::PrepareFailure::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "execution",
                        "model-evaluator-binding-source-matches-model-system",
                    ),
                ),
            ));
        }
        Ok(BoundModelSystem { system, binding })
    }

    /// The underlying model metadata and identity surface.
    #[must_use]
    pub fn model_system(&self) -> &ModelSystem<'a> {
        self.system.as_ref()
    }

    /// Expand the model under its step footprints while evaluating checked
    /// clauses through this worker's local binding.
    pub fn successors_enforced(
        &self,
        state: &ModelSimState,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
        self.system
            .successors_within_with_binding(state, &|_| BTreeSet::new(), &self.binding)
            .map_err(|stopped| match stopped {
                WithinStop::Expansion(stop) => stop,
                WithinStop::Footprint(_) | WithinStop::Violation(_) => walk::stop(BROKEN),
            })
    }

    /// Expand under an explicit canonical-key allowance while retaining the
    /// ordinary bounded successor metadata.
    pub fn successors_bounded_with_identity(
        &self,
        state: &ModelSimState,
        _identity: IdentityLimits,
    ) -> Result<
        crate::simulation::subject::Bounded<ModelTransition, ModelSimState>,
        ModelKeyExpansionError,
    > {
        Ok((
            self.successors(state)?,
            crate::simulation::subject::Cut::default(),
        ))
    }
}

impl<'a, Binding> BoundModelSystem<'a, Binding> {
    /// Consume the binding and return the unchanged model system. Call this
    /// on its owner worker after bound evaluation is complete.
    #[must_use]
    pub fn into_unbound(self) -> ModelSystem<'a> {
        let Self { system, binding } = self;
        drop(binding);
        std::sync::Arc::try_unwrap(system)
            .ok()
            .expect("bound worker is the only structural system owner")
    }

    /// Drop this worker's evaluator binding and return the shared structural
    /// system to its coordinator.
    #[must_use]
    pub fn into_shared_unbound(self) -> std::sync::Arc<ModelSystem<'a>> {
        let Self { system, binding } = self;
        drop(binding);
        system
    }
}

impl<'a, Binding> std::ops::Deref for BoundModelSystem<'a, Binding> {
    type Target = ModelSystem<'a>;

    fn deref(&self) -> &Self::Target {
        self.system.as_ref()
    }
}

/// An expression meter, shared across a source-plan request when enabled.
pub enum EvaluationMeter<'a> {
    /// An explicit diagnostic owner; ordinary caller tokens cannot replace it.
    Diagnostic(Box<fsl_foundation::budget::DiagnosticMeter>),
    /// The existing independent evaluation contract outside source planning.
    Local(Box<filament_exact::Meter>),
    /// The request's serialized accounting session.
    Shared(std::sync::MutexGuard<'a, filament_exact::Meter>),
}

/// A diagnostic evaluator's actual owner and first original charge denial.
struct DiagnosticAccounting {
    budget: fsl_foundation::budget::DiagnosticBudget,
    stopped: DiagnosticStopSlot,
}

type DiagnosticStopSlot =
    std::sync::Arc<std::sync::Mutex<Option<fsl_foundation::budget::DiagnosticStop>>>;
impl EvaluationMeter<'_> {
    /// Preserve consumed counters while attaching the caller's cancellation.
    #[implements("FR-226-AC-13")]
    pub fn with_cancel(mut self, cancel: filament_exact::Cancel) -> Self {
        if let Self::Diagnostic(meter) = &self {
            meter.observe_cancellation(&cancel);
            return self;
        }
        *std::ops::DerefMut::deref_mut(&mut self) =
            std::ops::Deref::deref(&self).clone().with_cancel(cancel);
        self
    }
}
impl std::ops::Deref for EvaluationMeter<'_> {
    type Target = filament_exact::Meter;
    #[implements("FR-226-AC-13")]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Diagnostic(meter) => meter,
            Self::Local(meter) => meter,
            Self::Shared(meter) => meter,
        }
    }
}
impl std::ops::DerefMut for EvaluationMeter<'_> {
    #[implements("FR-226-AC-13")]
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Self::Diagnostic(meter) => meter,
            Self::Local(meter) => meter,
            Self::Shared(meter) => meter,
        }
    }
}
/// The session policy shared by native protocol preparation and diagnostics.
#[must_use]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn native_protocol_session_policy() -> filament_eval::SessionLimits {
    crate::value::native_protocol_session_policy()
}

impl ModelSystem<'_> {
    /// Compare ordered findings using this request's persistent output owner.
    ///
    /// # Errors
    /// The owner is unavailable or exact typed cause comparison exceeds its
    /// remaining allowance.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn findings_equal(
        &self,
        actual: &[ModelFinding],
        recorded: &[ModelFinding],
    ) -> Result<bool, ModelFindingCompareFailure> {
        model_findings_equal_for_request(actual, recorded, &self.output_admission)
    }

    /// Compare the recorded trace, effects, attempted invocation and boundary
    /// partitions using this request's persistent output owner. Operational
    /// initial context is excluded, as in the original payload equality.
    ///
    /// # Errors
    /// The owner is unavailable or exact typed finding comparison exceeds its
    /// remaining allowance.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn traces_equal(
        &self,
        actual: &ModelTrace,
        recorded: &ModelTrace,
    ) -> Result<bool, ModelFindingCompareFailure> {
        model_traces_equal_for_request(actual, recorded, &self.output_admission)
    }

    /// Use this independently owned, already admitted system for diagnostics.
    ///
    /// Consumes the system; it cannot change a borrowed verdict evaluator.
    /// The caller supplies both the request-wide diagnostic grant and the
    /// per-expansion candidate bound. This neither admits a model nor explores
    /// states; initial-model admission and retained model storage remain the
    /// caller's responsibility.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn for_diagnostics(
        self,
        budget: &fsl_foundation::budget::DiagnosticBudget,
        expansion: ExpansionLimits,
    ) -> Self {
        let original = self.for_diagnostics_using(
            budget,
            expansion,
            &mut || Ok::<_, core::convert::Infallible>(()),
            &mut || Ok::<_, core::convert::Infallible>(()),
        );
        match original {
            Ok(system) => system,
            Err(never) => match never {},
        }
    }

    /// SAME original constructor order. Admission hooks precede the real
    /// clone/holder steps and add no semantic policy to the legacy entry.
    #[implements("FR-226-AC-13")]
    fn for_diagnostics_using<E>(
        mut self,
        budget: &fsl_foundation::budget::DiagnosticBudget,
        expansion: ExpansionLimits,
        before_meter: &mut impl FnMut() -> Result<(), E>,
        before_holder: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        before_meter()?;
        let meter = filament_exact::Meter::clone(&budget.meter());
        self.meter = *meter.limits();
        self.limits = expansion;
        before_holder()?;
        self.shared_meter = std::sync::Arc::new(std::sync::Mutex::new(meter));
        self.shared_limits = std::sync::Mutex::new(self.meter);
        self.shared_accounting = std::sync::atomic::AtomicBool::new(true);
        self.request_cancel = std::sync::Mutex::new(Some(budget.cancellation_token()));
        self.probability_work = None;
        self.probability_cancel = None;
        self.probability_admission = std::sync::Mutex::new(None);
        // Optional key storage and its local meter belong to the old phase.
        // Diagnostic key users recompute instead of inheriting that allowance.
        self.transition_keys = std::sync::Mutex::new(TransitionKeys::default());
        let shared_budget = budget.clone();
        before_holder()?;
        self.diagnostic_budget = Some(DiagnosticAccounting {
            budget: shared_budget,
            stopped: std::sync::Arc::new(std::sync::Mutex::new(None)),
        });
        Ok(self)
    }

    /// Fund the actual new local accounting holders at their ORIGINAL
    /// construction steps. The upstream admitted input/world/type tables
    /// remain original borrows; this does not census or copy that parent.
    ///
    /// # Errors
    /// The first original retained-data/work/cancellation refusal, before
    /// that declined step. Native Arc::new/Clone keeps its physical contract.
    #[implements("FR-226-AC-13")]
    pub(crate) fn for_diagnostics_with_budget(
        self,
        budget: &fsl_foundation::budget::DiagnosticBudget,
        expansion: ExpansionLimits,
    ) -> Result<Self, fsl_foundation::budget::BudgetStop> {
        let work = || {
            budget.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(filament_exact::Integer::from(1_u64)),
            )
        };
        self.for_diagnostics_using(budget, expansion, &mut || work(), &mut || {
            work()?;
            // Fixed logical holder payload +actual first outgoing handle.
            // Each grant immediately precedes its OWN Arc construction;
            // the later holder is never initialized before this one exists.
            budget.retain(256 + 8)
        })
    }

    /// Move the first original charge stop out after terminating a diagnostic
    /// invocation. No denied amount is reconstructed and no cause is cloned.
    /// Ordinary verdict evaluators and completed diagnostic calls have none.
    ///
    /// # Panics
    /// A poisoned diagnostic-stop lock indicates an evaluator invariant failure.
    #[implements("FR-226-AC-13")]
    pub fn take_diagnostic_stop(&self) -> Option<fsl_foundation::budget::DiagnosticStop> {
        self.diagnostic_budget.as_ref().and_then(|accounting| {
            accounting
                .stopped
                .lock()
                .expect("diagnostic stop lock")
                .take()
        })
    }

    /// The original native session policy of independent protocol expression
    /// invocations on both routes. The ordinary Machine constructor consumes
    /// the same owner accessor. This is separate from scalar limits and from
    /// the request's cumulative diagnostic work/storage allowance.
    #[must_use]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn native_protocol_session_policy(&self) -> filament_eval::SessionLimits {
        native_protocol_session_policy()
    }

    /// Preserve the first original diagnostic cause by move. A caller without
    /// the actual diagnostic owner receives its original cause back.
    pub(crate) fn remember_diagnostic_stop(
        &self,
        cause: fsl_foundation::budget::DiagnosticStop,
    ) -> Result<(), fsl_foundation::budget::DiagnosticStop> {
        let Some(accounting) = &self.diagnostic_budget else {
            return Err(cause);
        };
        let mut first = accounting.stopped.lock().expect("diagnostic stop lock");
        if first.is_none() {
            *first = Some(cause);
        }
        Ok(())
    }

    /// Diagnostic work keeps its grant's token even when an ordinary native
    /// caller supplies another signal. Reading that signal never trips it.
    #[implements("FR-226-AC-13")]
    fn evaluation_cancel(
        &self,
        signal: Option<&filament_exact::Cancel>,
    ) -> Option<filament_exact::Cancel> {
        match &self.diagnostic_budget {
            Some(accounting) => {
                if let Some(signal) = signal {
                    accounting.budget.observe_cancellation(signal);
                }
                Some(accounting.budget.cancellation_token())
            }
            None => signal.cloned(),
        }
    }

    /// Native receiver identity text and its type-owned canonical reference.
    ///
    /// # Errors
    /// A state whose object reference cannot be reconstructed.
    pub fn invocation_receivers(
        &self,
        state: &ModelSimState,
    ) -> Result<Vec<(String, filament_exact::ObjectReference)>, ExpansionStop> {
        walk::rows_of(self, state.state()).and_then(|rows| {
            rows.into_iter()
                .map(|row| {
                    let text = encode::reference_canonical_text(&row.reference)
                        .map_err(|_| walk::stop(BROKEN))?;
                    Ok((text, row.reference))
                })
                .collect()
        })
    }

    /// Visit operations in the supplied admitted declaration order, then
    /// canonical receivers, then Boolean/finite-Int arguments in typed order.
    /// The callback gates runtime evaluation; outcomes are delivered one at a
    /// time through the same native apply/complete relation as other callers.
    ///
    /// # Errors
    /// Native expansion or evaluation failure; caller stops are returned as
    /// `Stopped`, never converted to a model failure.
    pub fn visit_plan_candidates(
        &self,
        state: &ModelSimState,
        operations: &[(EffectiveId, String)],
        cancel: Option<&filament_exact::Cancel>,
        visitor: &mut dyn for<'event> FnMut(NativeCandidateEvent<'event>) -> NativeCandidateControl,
    ) -> Result<NativeCandidateVisit, NativeCandidateError> {
        self.shared_accounting
            .store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(cancel) = cancel {
            self.cancel_plan_with(cancel);
        }
        walk::visit_plan_candidates(self, state, operations, None, cancel, visitor)
    }

    /// Visit native plan candidates while deferring the timed model's guard
    /// preconditions to its timed relation. Timed guards combine data and
    /// clock predicates, so evaluating them in the discrete relation would
    /// reject valid candidates before an elapsed delay is selected.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn visit_timed_plan_candidates(
        &self,
        state: &ModelSimState,
        operations: &[(EffectiveId, String)],
        timed_guards: &[(EffectiveId, String, String)],
        cancel: Option<&filament_exact::Cancel>,
        visitor: &mut dyn for<'event> FnMut(NativeCandidateEvent<'event>) -> NativeCandidateControl,
    ) -> Result<NativeCandidateVisit, NativeCandidateError> {
        self.shared_accounting
            .store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(cancel) = cancel {
            self.cancel_plan_with(cancel);
        }
        walk::visit_plan_candidates(self, state, operations, Some(timed_guards), cancel, visitor)
    }

    /// Charge one unit of FR-161 path-lifting work to this model's active
    /// evaluation meter.
    #[implements("FR-161-AC-5")]
    pub fn charge_concretisation_work(&self) -> Result<(), crate::simulation::ExpansionStop> {
        use crate::simulation::{ExpansionLimit, ExpansionStop};
        use filament_exact::{Charge, ChargePoint};

        self.shared_meter
            .lock()
            .expect("evaluation meter lock")
            .charge(Charge::new(ChargePoint::GraphEdge).work(filament_exact::Integer::one()))
            .map_err(|incomplete| ExpansionStop {
                allocation_requested: None,
                cause: EXHAUSTED,
                limit: Some(ExpansionLimit::EvaluationMeter(incomplete.limit_kind)),
            })
    }

    /// Run one narrowing evaluation (FR-120 "Directly solved assignments")
    /// against the meter its accounting owns: the request's shared session
    /// when plan accounting is shared, so the evaluation is charged to it, and
    /// otherwise a fresh meter.
    pub(crate) fn with_narrowing_meter(
        &self,
        cancel: Option<&filament_exact::Cancel>,
        evaluate: &mut dyn FnMut(&mut filament_exact::Meter),
    ) {
        if self.shares_evaluation_meter() {
            let mut meter = self
                .shared_meter
                .lock()
                .expect("evaluation meter lock")
                .clone();
            evaluate(&mut meter);
            *self.shared_meter.lock().expect("evaluation meter lock") = meter;
            return;
        }
        let meter = self.fresh_meter();
        let mut meter = match cancel {
            Some(cancel) => meter.with_cancel(cancel.clone()),
            None => meter,
        };
        evaluate(&mut meter);
    }

    /// A fresh evaluation meter, sharing the diagnostic owner's work when
    /// installed, otherwise the probability item's work when applicable.
    #[implements("FR-226-AC-13")]
    pub fn fresh_meter(&self) -> filament_exact::Meter {
        if let Some(budget) = &self.diagnostic_budget {
            return filament_exact::Meter::clone(&budget.budget.meter());
        }
        let meter = match &self.probability_work {
            Some(scope) => scope.meter(),
            None => filament_exact::Meter::new(self.meter),
        };
        match &self.probability_cancel {
            Some(cancel) => meter.with_cancel(cancel.clone()),
            None => meter,
        }
    }

    /// Set the ordered admission for the sample currently using this worker.
    #[implements("FR-191-AC-8")]
    pub fn set_probability_admission(&self, admission: Option<filament_exact::WorkScopeAdmission>) {
        *self
            .probability_admission
            .lock()
            .expect("probability admission lock") = admission;
    }

    /// The ordered admission for this worker's current sample, if any.
    #[implements("FR-191-AC-8")]
    pub(crate) fn probability_admission(&self) -> Option<filament_exact::WorkScopeAdmission> {
        self.probability_admission
            .lock()
            .expect("probability admission lock")
            .clone()
    }

    /// Run one model operation under its ticket's ordered work admission.
    #[implements("FR-191-AC-8")]
    pub fn with_probability_admission<T>(
        &self,
        operation: impl FnOnce() -> T,
    ) -> Result<T, crate::simulation::ExpansionStop> {
        let Some(admission) = self.probability_admission() else {
            return Ok(operation());
        };
        let turn = loop {
            if self
                .probability_cancel
                .as_ref()
                .is_some_and(filament_exact::Cancel::poll)
            {
                return Err(crate::simulation::ExpansionStop {
                    allocation_requested: None,
                    cause: EXHAUSTED,
                    limit: Some(crate::simulation::ExpansionLimit::EvaluationMeter(
                        filament_exact::LimitKind::WorkUnits,
                    )),
                });
            }
            match admission.try_enter() {
                Ok(turn) => break turn,
                Err(filament_exact::WorkScopeTicketError::Pending) => {
                    std::thread::yield_now();
                }
                Err(
                    filament_exact::WorkScopeTicketError::Passed
                    | filament_exact::WorkScopeTicketError::OutOfRange
                    | filament_exact::WorkScopeTicketError::Cancelled,
                ) => {
                    return Err(crate::simulation::ExpansionStop {
                        allocation_requested: None,
                        cause: BROKEN,
                        limit: None,
                    });
                }
            }
        };
        let result = operation();
        drop(turn);
        Ok(result)
    }
}

/// One element-count member of a pure-clock collection: the object type
/// holding it, the member, and the count's `min` and `max`.
pub(crate) type ClockCount = (DeclarationKey, StateField, u64, Option<u64>);

/// The admitted member-record type for each key of each bounded population's
/// object universe.
type AdmittedTypes = BTreeMap<(UniverseId, String), DeclarationKey>;

/// The (population, member type) records of each (universe, key) that the
/// initial states give more than one type.
type SplitIdentities = BTreeMap<(UniverseId, String), BTreeSet<(DeclarationKey, DeclarationKey)>>;

/// The type of the member record an initial state admits for each key of each
/// bounded population's object universe. FR-125 gives a universe key one type
/// across the subject's initial states and every bounded population. Equal
/// keys in two object universes (unrelated type hierarchies) name two objects.
///
/// # Errors
///
/// An admission failure for a record with no reference. Keys with two types
/// are retained for the later claim-instance decision.
#[implements("FR-125-AC-9", "FR-125-AC-23")]
fn admitted_types(
    model: &StateModel,
    universes: &BTreeMap<DeclarationKey, Vec<String>>,
    initial: &[ModelSimState],
) -> Result<(AdmittedTypes, SplitIdentities), AdmissionFailure> {
    let mut records = SplitIdentities::new();
    for state in initial {
        for (population, objects) in &state.state().populations {
            if !universes.contains_key(population) {
                continue;
            }
            for (key, object) in objects.iter() {
                let universe = model
                    .object_reference(&object.type_identity, key)?
                    .universe()
                    .clone();
                records
                    .entry((universe, key.to_string()))
                    .or_default()
                    .insert((population.clone(), object.type_identity.clone()));
            }
        }
    }
    let mut admitted = AdmittedTypes::new();
    records.retain(|identity, held| {
        let mut types = held.iter().map(|(_, object_type)| object_type);
        let Some(first) = types.next() else {
            return false;
        };
        if types.any(|other| other != first) {
            return true;
        }
        admitted.insert(identity.clone(), first.clone());
        false
    });
    Ok((admitted, records))
}

impl crate::simulation::ConflictingIdentity {
    /// The typed admission refusal of this conflict (FR-125-AC-9): the key and
    /// both types.
    #[must_use]
    pub fn admission_failure(&self) -> AdmissionFailure {
        refused(
            Code::InvalidRuntimeInput,
            "conflicting-identity",
            &[
                ("key", self.key.clone()),
                ("first_type", self.first_type.clone()),
                ("second_type", self.second_type.clone()),
            ],
        )
    }
}

fn record(code: Code, cause: &'static str, fields: &[(&'static str, String)]) -> AdmissionRecord {
    AdmissionRecord {
        catalog: filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause),
        fields: fields.iter().cloned().collect(),
        path: Vec::new(),
        kernel: None,
    }
}

impl<'a> ModelSystem<'a> {
    /// The actual admitted model used by this system's reference operations.
    /// Borrowing this owner preserves the connection to native state identity.
    pub fn reference_model(&self) -> &StateModel {
        &self.model
    }

    /// The genuine normalization owners retained by this actual runtime.
    #[implements("FR-940-AC-61")]
    pub fn reference_normalized_models(&self) -> &[fsl_semantics::model::intake::NormalizedModel] {
        self.model.normalized_models().unwrap_or_default()
    }

    /// Observe this execution's exact prepared package model without creating
    /// another normalization owner or admitting a foreign Bare context.
    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    pub(super) fn package_protocol_observation(
        &self,
        selection: &filament_checked::model::domain_package::DomainPackageRef,
        state: &ModelSimState,
    ) -> Result<
        filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'static>,
        >,
        filament_semantic_value::catalog::InternalFault,
    > {
        let AdmittedModel::Package(prepared) = &self.model else {
            return Err(filament_semantic_value::catalog::InternalFault::new(
                "model-simulation",
                "package-observation-has-its-original-prepared-model",
            ));
        };
        let owner = self.input.package_owner().ok_or_else(|| {
            filament_semantic_value::catalog::InternalFault::new(
                "model-simulation",
                "package-observation-input-belongs-to-its-original-owner",
            )
        })?;
        Ok(owner.package().admit_prepared_protocol_state(
            prepared,
            selection,
            state.state(),
            state_document(),
        ))
    }

    /// Run only this model's exact retained first-O environment. An equal
    /// independent state or observation carries no authority to replace it.
    /// The constructor already validated the original package input; this
    /// immutable owner supplies its original world and declaration table.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-533-AC-5")]
    #[cfg(test)]
    pub(crate) fn evaluate_precheck_package_frame_diagnostic(
        &self,
        current: (
            &ModelSimState,
            &fsl_semantics::model::observation::Observation,
        ),
        selected: (
            &fsl_package_read::BareSlot,
            &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        ),
        frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        invocation: (
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        budget: &fsl_foundation::budget::DiagnosticBudget,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        let prepared = self
            .precheck_package_context(current)
            .map_err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault)?;
        crate::value::evaluate_owned_package_protocol_frame_diagnostic(
            prepared,
            selected,
            frame,
            &current.1.environment,
            invocation,
            budget,
        )
    }

    /// Same original first-O owner with mandatory prepared native points.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-533-AC-5")]
    pub(crate) fn evaluate_precheck_package_frame_with_points_diagnostic(
        &self,
        current: (
            &ModelSimState,
            &fsl_semantics::model::observation::Observation,
        ),
        selected: (
            &fsl_package_read::BareSlot,
            &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        ),
        frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        invocation: (
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        budget: &fsl_foundation::budget::DiagnosticBudget,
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
        let prepared = self
            .precheck_package_context(current)
            .map_err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault)?;
        crate::value::evaluate_owned_package_protocol_frame_with_points_diagnostic(
            prepared,
            selected,
            frame,
            &current.1.environment,
            invocation,
            budget,
            points,
        )
    }

    /// Lend the same model-owned package authorities to protocol expression,
    /// clause and static-reader consumers. This cannot construct a new O or
    /// accept a caller-supplied world or declaration table.
    #[implements("FR-226-AC-13", "FR-533-AC-5")]
    pub(crate) fn precheck_package_context(
        &self,
        current: (
            &ModelSimState,
            &fsl_semantics::model::observation::Observation,
        ),
    ) -> Result<
        (
            &fsl_package_read::BareWorld,
            &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        ),
        filament_semantic_value::catalog::InternalFault,
    > {
        let invalid = || {
            filament_semantic_value::catalog::InternalFault::new(
                "model-simulation",
                "package-native-frame-borrows-its-original-precheck-observation",
            )
        };
        let (state, observation) = current;
        let Some(original_state) = self.precheck_observation.get().and_then(Option::as_ref) else {
            return Err(invalid());
        };
        let Some(Ok(original_observation)) = self.precheck_native_observation.get() else {
            return Err(invalid());
        };
        if !std::ptr::eq(state, original_state) || !std::ptr::eq(observation, original_observation)
        {
            return Err(invalid());
        }
        let AdmittedModel::Package(prepared) = &self.model else {
            return Err(invalid());
        };
        let owner = self.original_package_owner.ok_or_else(invalid)?;
        Ok((owner.refinement_world(), prepared.clock_declarations()))
    }

    /// Lend the actual admitted BarePackage that owns this authenticated
    /// original first-state/O context. Preparation borrows its existing world
    /// through precheck_package_context; neither port creates an authority.
    #[implements("FR-226-AC-13")]
    pub(crate) fn precheck_package_owner(
        &self,
        current: (
            &ModelSimState,
            &fsl_semantics::model::observation::Observation,
        ),
    ) -> Result<
        &'a fsl_package_read::BarePackage<'a>,
        filament_semantic_value::catalog::InternalFault,
    > {
        self.precheck_package_context(current)?;
        self.original_package_owner
            .map(|owner| owner.package())
            .ok_or_else(|| {
                filament_semantic_value::catalog::InternalFault::new(
                    "model-simulation",
                    "the-authenticated-precheck-context-retains-its-original-package-owner",
                )
            })
    }

    /// Lend the original package clause rows only after authenticating both
    /// retained first-state/O pointers and their PackageModelInput owner.
    /// These are the declaration fields moved by the original input builder;
    /// this getter does not list, select, copy or prepare package nodes.
    #[implements("FR-226-AC-13")]
    pub(crate) fn precheck_package_state_clauses(
        &self,
        current: (
            &ModelSimState,
            &fsl_semantics::model::observation::Observation,
        ),
    ) -> Result<&[input::StateClauseEntry], filament_semantic_value::catalog::InternalFault> {
        self.precheck_package_context(current)?;
        self.original_package_owner
            .map(|owner| owner.state_clauses())
            .ok_or_else(|| {
                filament_semantic_value::catalog::InternalFault::new(
                    "model-simulation",
                    "the-authenticated-package-context-retains-its-original-clause-rows",
                )
            })
    }

    /// Lend every actual declared and derived field-vector backing retained by
    /// this original model. Aliases are allowed; the request ledger owns
    /// sharing recognition and admission, never this metadata visitor.
    #[implements("FR-226-AC-13")]
    pub(crate) fn try_for_each_prepared_field_product<E>(
        &self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&std::sync::Arc<Vec<StateField>>) -> Result<(), E>,
        native: &mut impl FnMut(AdmissionFailure) -> E,
    ) -> Result<(), E> {
        self.model.try_for_each_prepared_field_product(
            work,
            &mut |_, fields| visit(fields),
            native,
        )?;
        work(1)?;
        let mut fields = self.fields.values();
        loop {
            work(1)?;
            let Some(fields) = fields.next() else {
                break;
            };
            visit(fields)?;
        }
        Ok(())
    }

    /// Apply integer-range proof bounds to matching unbounded state-field
    /// roots in an EN-1 model check. The ordinary FR-120 simulation API
    /// remains unbounded unless a caller explicitly opts into this behavior.
    #[implements("FR-281-AC-22")]
    #[implements("FR-226-AC-13")]
    pub fn with_proof_bounds(mut self, proof_bounds: &[ProofBound]) -> Self {
        self.precheck_observation = std::sync::OnceLock::new();
        self.precheck_native_observation = std::sync::OnceLock::new();
        self.precheck_native_facts = std::sync::OnceLock::new();
        self.proof_integer_ranges = proof_bounds
            .iter()
            .filter_map(|proof| {
                if proof.kind() != Some(DomainKind::Integer) {
                    return None;
                }
                let DomainKey::Node { path, .. } = proof.domain() else {
                    return None;
                };
                if path.len() != 2 || path.first() != Some(&0) {
                    return None;
                }
                let FiniteBound::IntegerRange(range) = proof.bound() else {
                    return None;
                };
                Some((proof.domain().clone(), range.clone()))
            })
            .collect();
        self
    }

    /// What this system reads of its package (FR-531, FR-940).
    pub fn input(&self) -> &ModelCheckInput<'a> {
        &self.input
    }

    /// The source package this system is over, for an engine with no
    /// package form yet; `None` on the package route.
    pub fn source_package(&self) -> Option<&'a CheckedPackage> {
        self.input.source_package()
    }

    /// The evaluator of the package's checked forms.
    pub(crate) fn evaluator(&self) -> &'a dyn ModelEvaluator {
        self.input.evaluator
    }

    /// The package's `terminal` declarations (FR-411).
    pub(crate) fn terminals(&self) -> &[input::ModelTerminal<'a>] {
        self.input.terminals.as_deref().unwrap_or_default()
    }

    /// Resolve a checked operation's declaring type without substituting the
    /// receiver's inheriting type. Owner-chain lookup work belongs to the caller.
    ///
    /// # Errors
    /// Returns the work hook's first refusal unchanged.
    pub fn declaration_key_with_work<E>(
        &self,
        effective: &EffectiveId,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&DeclarationKey>, E> {
        self.model.declaration_key_with_work(effective, work)
    }

    /// Every field some operation's frame grants: the fields it writes and
    /// every field of a type it creates.
    fn granted(&self) -> BTreeSet<DeclarationKey> {
        let mut granted = BTreeSet::new();
        for declaration in self.types.object_types() {
            if self.model.type_key(declaration.key()).is_none() {
                continue;
            }
            for operation in self.operations.declared_by(declaration.key()) {
                let effect = operation.effect();
                granted.extend(effect.written_fields().cloned());
                for created in self.creatable_types(effect) {
                    if let Some(type_fields) = self.fields.get(&created) {
                        granted.extend(type_fields.iter().map(|field| field.key.clone()));
                    }
                }
            }
        }
        granted
    }

    /// Whether FR-120's requires-bound check ([`check_model_bounds`])
    /// admits this system: every root of [`Self::domains`] is bounded.
    /// Every expansion entry point runs that check before expanding.
    pub(crate) fn bounded(&self) -> bool {
        *self
            .bounded
            .get_or_init(|| check_model_bounds(self, crate::simulation::BOUND_POSITIONS).is_ok())
    }

    /// The declarations every value of this system is encoded under: the
    /// package's record, tuple, union and variant types (FR-181).
    /// The values a candidate gives `field` of an object of `type_key`
    /// over the objects `references`: its FR-120 domain, except that the
    /// element count of a pure-clock `Set` or `OrderedSet` whose `min`
    /// exceeds 1 has no value (FR-230 "Initial element count": a set holds
    /// at most one bare clock), so no object of the type is created.
    pub(in crate::simulation::model) fn field_domain(
        &self,
        type_key: &DeclarationKey,
        field: &StateField,
        references: &[ObjectReference],
    ) -> Result<Option<domain::Domain>, ExpansionStop> {
        self.field_domain_with_clock_selectors(type_key, field, references, None)
    }

    #[implements("FR-281-AC-22")]
    #[implements("FSpec-FR-331-AC-50")]
    fn field_domain_with_clock_selectors(
        &self,
        type_key: &DeclarationKey,
        field: &StateField,
        references: &[ObjectReference],
        selectors: Option<&domain::ClockSelectorMaxima>,
    ) -> Result<Option<domain::Domain>, ExpansionStop> {
        // A map's keys come from typed state input. A frame cannot enumerate
        // replacements for a clock-bearing map as if it were a bare count.
        if clock_size::selected_map(&self.clock_size_places, &field.key) {
            return Ok(None);
        }
        let infeasible = self.clock_counts.iter().any(|(key, count, min, max)| {
            key == type_key && count.key == field.key && max.is_some_and(|max| max < *min)
        });
        if infeasible {
            return Ok(Some(domain::Domain::Listed(Vec::new())));
        }
        if !field.optional && matches!(&field.value_type, ValueType::Integer) {
            let key = (|| {
                let effective_type = self
                    .types
                    .object_types()
                    .map(|declaration| declaration.key())
                    .find(|owner| self.model.type_key(owner.clone()) == Some(type_key))?;
                let attributes = self.types.attributes(effective_type)?;
                let attribute = attributes
                    .into_iter()
                    .find(|attribute| attribute.field().name() == field.name)?;
                let owner = attribute.owner();
                let original = owner.original();
                let node = fsl_semantics::model::key::model_node_key(
                    original.package(),
                    "model",
                    "object_type",
                    original.node(),
                )
                .ok()?;
                let ordinal = self
                    .own_field_ordinal(&owner, &field.name)
                    .and_then(|ordinal| u32::try_from(ordinal).ok())?;
                Some(DomainKey::Node {
                    node,
                    path: vec![0, ordinal],
                })
            })();
            let Some(key) = key else {
                return Ok(None);
            };
            if let Some(range) = self.proof_integer_ranges.get(&key) {
                return self.value_domain_with_clock_selectors(
                    &ValueType::Int(range.clone()),
                    references,
                    selectors,
                );
            }
        }
        self.value_domain_with_clock_selectors(&field.value_type, references, selectors)
    }

    pub(crate) fn typing(&self) -> encode::Typing<'_> {
        encode::Typing::with_variants(self.types, self.input.variant_types)
            .with_enums(self.input.enums)
            .with_enum_members(self.input.enum_members)
            .with_tuple_positions(&self.tuple_positions)
            .with_clock_members(&self.clock_counts, &self.clock_bits)
            .with_clock_sizes(&self.clock_size_places, &self.clock_size_record_orders)
            .with_names(&self.key_names)
            .with_state_fields(&self.fields)
    }

    /// [`Self::typing`] for values alone, which hold no element-count
    /// member: it lives as long as the package.
    pub(crate) fn value_typing(&self) -> encode::Typing<'a> {
        encode::Typing::with_variants(self.types, self.input.variant_types)
            .with_enums(self.input.enums)
            .with_enum_members(self.input.enum_members)
    }

    /// Check the universes, then admit each initial document in the given
    /// order, returning the first failure (FR-120 "Initial states").
    ///
    /// # Errors
    ///
    /// FR-106's [`AdmissionFailure`]: `Refused` or `Incomplete`, one record.
    pub fn new(request: ModelSimulationRequest<'a>) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over(request, selections, None, None)
    }

    /// Select this operation's canonical identity allowance without copying its backend.
    #[must_use]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn with_identity_limits(mut self, identity: IdentityLimits) -> Self {
        self.identity = identity;
        self
    }

    /// The canonical identity allowance selected for this owned operation.
    pub fn identity_limits(&self) -> IdentityLimits {
        self.identity
    }

    /// Admit the complete initial-state domain over supplied universes when
    /// no initial snapshot is selected; with snapshots, admit them as `new` does.
    /// Population and value bounds are checked before exploration or sampling.
    ///
    /// # Errors
    /// The same model and universe admission failures as [`Self::new`].
    #[implements("FR-120-AC-37", "FR-120-AC-38", "FR-752-AC-12")]
    pub fn new_for_initial_domain(
        request: ModelSimulationRequest<'a>,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over_with_initial_set(request, selections, None, None, InitialSet::Domain)
    }

    /// [`Self::new`] over the `model_selections` rows the subject reads: those
    /// of the identities its universes cover (FR-124-AC-12). Only the derived
    /// deadlock-freedom item reads a subject this way: it classifies the
    /// terminal states of the identities the subject reads and no other. When
    /// the universes cover every selection or none, this is [`Self::new`].
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    #[implements("FR-124-AC-12")]
    pub fn new_over_read_identities(
        request: ModelSimulationRequest<'a>,
    ) -> Result<Self, AdmissionFailure> {
        use fsl_semantics::model::observation::ModelSelections;

        let read = selected_model_identities(request.input.model_selections, &request.universes);
        if read.len() == request.input.model_selections.len() {
            return Self::new(request);
        }
        let sources = request.input.source_packages;
        Self::over(request, ModelSelections::new(&read, sources), None, None)
    }

    /// [`Self::new`] with the caller's cancellation shared by qualified
    /// reward-expression meters during reward admission.
    ///
    /// # Errors
    /// The same admission failures as [`Self::new`]; cancelled evaluation
    /// is incomplete and retains the cause on the supplied token.
    pub fn new_with_cancel(
        request: ModelSimulationRequest<'a>,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over(request, selections, Some(cancel), None)
    }

    /// Admit a probability item's system with its work scope already attached,
    /// including reward admission before any initial-state or claim reads.
    ///
    /// # Errors
    /// Ordinary admission failures, or the original scalar stop from a
    /// reward read admitted against the probability item's work scope.
    #[implements("FR-921-AC-29")]
    pub fn new_with_work_scope(
        request: ModelSimulationRequest<'a>,
        scope: filament_exact::WorkScope,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::with_work_scope_over(
            request,
            selections,
            None,
            InitialSet::Snapshots,
            scope,
            cancel,
        )
    }

    #[implements("FR-921-AC-29")]
    fn with_work_scope_over(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        other_models: Option<&StateModel>,
        initial_set: InitialSet,
        scope: filament_exact::WorkScope,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let system = Self::over_without_replay(
            request,
            selections,
            Some(cancel),
            other_models,
            Some(scope),
            initial_set,
        )?;
        system.check_rewards_metered(Some(cancel))?;
        Ok(system)
    }

    /// Rebuild this exact original subject with an independent probability
    /// worker sharing the caller's work entitlement and cancellation.
    ///
    /// Original model selections, universe handling and initial-state mode
    /// are retained; evaluated states, graph rows and caches are reconstructed.
    /// Reward admission uses the same scoped constructor as a fresh item.
    ///
    /// # Errors
    /// The original typed structural admission or scalar-evaluation stop.
    #[implements("FR-921-AC-29")]
    pub fn scoped_probability_worker(
        &self,
        scope: filament_exact::WorkScope,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let request = self.worker_request.clone();
        let other_models = self
            .worker_other_populations
            .as_ref()
            .map(|_| {
                StateModel::new(
                    request.input.model_inputs(),
                    request.input.types,
                    request.packages,
                    request.limits.normalization,
                )
            })
            .transpose()?;
        let selections = fsl_semantics::model::observation::ModelSelections::new(
            &self.worker_selections,
            request.input.source_packages,
        );
        Self::with_work_scope_over(
            request,
            selections,
            other_models.as_ref(),
            self.worker_initial_set,
            scope,
            cancel,
        )
    }

    /// Admit an independent probability worker system whose sample work
    /// shares `scope`; reward admission was already charged by the owner.
    #[implements("FR-191-AC-8")]
    pub fn new_probability_worker(
        request: ModelSimulationRequest<'a>,
        scope: filament_exact::WorkScope,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        let mut system = Self::over(request, selections, Some(cancel), None)?;
        system.probability_work = Some(scope);
        system.probability_cancel = Some(cancel.clone());
        Ok(system)
    }

    /// Validate the shared structural binding of an all-probability request.
    /// Reward evaluation belongs to each item's scoped constructor, so this
    /// preflight neither evaluates rewards nor returns an executable system.
    ///
    /// # Errors
    /// The structural admission failures of [`Self::new`]. Each item must
    /// still admit its rewards through [`Self::new_with_work_scope`].
    pub fn validate_probability_binding(
        request: ModelSimulationRequest<'a>,
    ) -> Result<(), AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over_without_replay(request, selections, None, None, None, InitialSet::Snapshots)
            .map(|_| ())
    }

    /// The model system's selected populations in ascending declaration-key
    /// order. This preserves a checked clause's population ordinal when a
    /// replay reconstructs an object-parameter binding.
    pub fn populations(&self) -> &[fsl_semantics::model::state::StatePopulation] {
        &self.populations
    }

    /// The first population overlapping `over` that the initial snapshot did
    /// not list. This is a request refusal check, performed after policy
    /// declaration resolution and before policy instancing.
    #[implements("FR-1012-AC-13", "FR-1013-AC-3")]
    pub fn unlisted_population_overlapping(
        &self,
        over: &ValueType,
    ) -> Option<&fsl_semantics::model::state::StatePopulation> {
        let ValueType::Reference(parameter) = over else {
            return None;
        };
        let initial = self.initial_base.first()?;
        self.populations.iter().find(|population| {
            self.overlaps(population, parameter.clone())
                && !initial.state().populations.contains_key(&population.key)
        })
    }

    /// The system of trace variable alias `alias` of a hyper clause (FR-173
    /// "Event-position form": each trace is read over its own model). A unit
    /// that selects several models gets [`Self::over_model`] the package the
    /// alias names, so a trace ranges over its own model's executions alone;
    /// a unit with one model gets [`Self::new`]. Admitted package inputs name
    /// their model by its identity; a hyper clause resolves its aliases
    /// through its authenticated subject mapping.
    ///
    /// # Errors
    ///
    /// As [`Self::new`] and [`Self::over_model`].
    #[implements("FR-173-AC-6")]
    pub fn for_alias(
        request: ModelSimulationRequest<'a>,
        alias: &str,
    ) -> Result<Self, AdmissionFailure> {
        if request.input.model_selections.len() < 2 {
            return Self::new(request);
        }
        let model = request
            .input
            .model_identity(alias)
            .ok_or_else(|| {
                refused(
                    Code::InvalidRuntimeInput,
                    "wrong-role-mapping",
                    &[("alias", alias.to_owned())],
                )
            })?
            .to_owned();
        Self::for_model_identity(request, &model)
    }

    /// Build an alias's model system from its own authenticated clause mapping
    /// or the source package's checked model selection.
    /// Snapshot admission keeps the original bytes and excludes only
    /// populations belonging to another selected model, as in
    /// [`Self::for_model_identity`].
    ///
    /// # Errors
    /// Refuses an unknown alias or unselected model with `wrong-role-mapping`,
    /// and preserves the native scoped model admission refusals.
    #[implements("FR-173-AC-6")]
    pub fn for_hyper_alias(
        request: ModelSimulationRequest<'a>,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        alias: &str,
    ) -> Result<Self, AdmissionFailure> {
        let models = clause.package_subject_models().or_else(|| {
            request.source_package().and_then(|package| {
                package
                    .checked()
                    .hyper_clauses()
                    .iter()
                    .find(|source| source.name() == clause.name())
                    .and_then(|source| source.package_subject_models())
            })
        });
        Self::for_hyper_alias_with_models(request, clause, alias, models)
    }

    /// Build a package-form alias's model system from its authenticated
    /// subject mapping. The package route has no source graph to recover this
    /// mapping from, so callers pass the metadata paired with the evaluator
    /// clause.
    ///
    /// # Errors
    ///
    /// Refuses an unknown alias or unselected model with `wrong-role-mapping`,
    /// and preserves the native scoped model admission refusals.
    #[implements("FR-173-AC-6")]
    pub fn for_hyper_alias_with_package_models(
        request: ModelSimulationRequest<'a>,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        alias: &str,
        models: &BTreeMap<String, Arc<str>>,
    ) -> Result<Self, AdmissionFailure> {
        Self::for_hyper_alias_with_models(request, clause, alias, Some(models))
    }

    #[implements("FR-173-AC-6")]
    fn for_hyper_alias_with_models(
        request: ModelSimulationRequest<'a>,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        alias: &str,
        models: Option<&BTreeMap<String, Arc<str>>>,
    ) -> Result<Self, AdmissionFailure> {
        let unknown_alias = || {
            refused(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
                &[("alias", alias.to_owned())],
            )
        };
        if !clause
            .identity()
            .aliases()
            .iter()
            .any(|declared| declared == alias)
        {
            return Err(unknown_alias());
        }
        let Some(models) = models else {
            return Self::for_alias(request, alias);
        };
        let identity = models.get(alias).ok_or_else(unknown_alias)?;
        if !request
            .input
            .model_selections
            .iter()
            .any(|model| model.identity.as_str() == identity.as_ref())
        {
            return Err(refused(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
                &[("model", identity.to_string())],
            ));
        }
        Self::for_model_identity(request, identity)
    }

    /// The effective identity of the object type the declaration `key`
    /// names, as the checked type environment knows it.
    pub fn type_identity(&self, key: &DeclarationKey) -> Option<EffectiveId> {
        self.model.type_identity(key)
    }

    /// Select an HP-1 subject by its admitted domain identity on either route.
    /// Unlike an alias lookup, this needs no source graph. Other selected
    /// models' universes and snapshot populations are scoped out as for a
    /// source hyper subject; undeclared populations still refuse admission.
    ///
    /// # Errors
    ///
    /// As [`Self::new`] and [`Self::over_model`].
    #[implements("FR-940-AC-61")]
    pub fn for_model_identity(
        request: ModelSimulationRequest<'a>,
        identity: &str,
    ) -> Result<Self, AdmissionFailure> {
        Self::for_model_identity_scoped(request, identity, None)
    }

    /// Admit one hyper trace's model with the caller's cancellation token.
    ///
    /// # Errors
    /// As [`Self::for_model_identity`], including cancellation during admission.
    #[implements("FR-170-AC-12", "FR-1051-AC-43")]
    pub fn for_model_identity_with_cancel(
        request: ModelSimulationRequest<'a>,
        identity: &str,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, AdmissionFailure> {
        Self::for_model_identity_scoped(request, identity, Some(cancel))
    }

    #[implements("FR-940-AC-61", "FR-170-AC-12")]
    fn for_model_identity_scoped(
        request: ModelSimulationRequest<'a>,
        identity: &str,
        cancel: Option<&filament_exact::Cancel>,
    ) -> Result<Self, AdmissionFailure> {
        if request.input.model_selections.len() > 1 {
            Self::over_model_of(request, identity, true, cancel, InitialSet::Snapshots)
        } else {
            let selections = request.input.model_inputs();
            Self::over(request, selections, cancel, None)
        }
    }

    /// [`Self::new`] over the one domain package `model` names, for a unit
    /// that selects several models (ADR-020 RM-1: a refinement's abstract
    /// and concrete subjects are two models of one checked package). The
    /// system holds that model's populations only.
    ///
    /// # Errors
    ///
    /// `invalid_runtime_input`/`wrong-role-mapping` when the package selects
    /// no model named `model`; otherwise as [`Self::new`].
    #[implements("FR-940-AC-61")]
    pub fn over_model(
        request: ModelSimulationRequest<'a>,
        model: &str,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_model_of(request, model, false, None, InitialSet::Snapshots)
    }

    /// [`Self::over_model`] with the original caller cancellation supplied to
    /// native admission and reward evaluation, as in [`Self::new_with_cancel`].
    ///
    /// # Errors
    /// Preserves the selected model's native admission failures and cancellation.
    #[implements("FR-1051-AC-43", "FR-940-AC-61")]
    pub fn over_model_with_cancel(
        request: ModelSimulationRequest<'a>,
        model: &str,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_model_of(request, model, false, Some(cancel), InitialSet::Snapshots)
    }

    /// Admit the tester's selected model, generating initial states only
    /// when the caller supplied no initial snapshot.
    ///
    /// # Errors
    /// Returns the selected model's original admission failure.
    #[implements("FR-752-AC-12", "FSpec-FR-824-AC-7")]
    pub fn for_model_based_test_in_model(
        request: ModelSimulationRequest<'a>,
        model: &str,
    ) -> Result<Self, AdmissionFailure> {
        let initial = if request.initial.is_empty() {
            InitialSet::Domain
        } else {
            InitialSet::Snapshots
        };
        Self::over_model_of(request, model, false, None, initial)
    }

    /// Admit the selected original model using the same active plan session
    /// that funded the package declaration. The checker borrows that session
    /// while building its own subject and keeps the original stops.
    ///
    /// # Errors
    /// Original setup accounting, cancellation or native model admission.
    pub fn over_plan_model(
        request: ModelSimulationRequest<'a>,
        model: &str,
        ledger: &plan_ledger::PlanLedger,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, FiniteReplayAdmissionError> {
        let selected = Self::select_model(&request, model)?;
        let selections = fsl_semantics::model::observation::ModelSelections::new(
            &selected,
            request.input.source_packages,
        );
        let system = Self::over_scoped(
            request,
            selections,
            Some(cancel),
            None,
            None,
            InitialSet::Snapshots,
            Some(ledger),
        )?;
        system.check_rewards_with_cancel(Some(cancel))?;
        Ok(system)
    }

    fn select_model(
        request: &ModelSimulationRequest<'_>,
        model: &str,
    ) -> Result<Vec<filament_checked::model::domain_package::DomainPackageRef>, AdmissionFailure>
    {
        let selected: Vec<_> = request
            .input
            .model_selections
            .iter()
            .filter(|selection| selection.identity == model)
            .cloned()
            .collect();
        if selected.is_empty() {
            return Err(refused(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
                &[("model", model.to_owned())],
            ));
        }
        Ok(selected)
    }

    /// [`Self::over_model`], skipping each universe of a population that
    /// another selected model owns when `skip_other_models` (a hyper clause's
    /// universes name the populations of every model its aliases range over).
    /// A universe of no selected model's population is refused either way.
    #[implements("FR-940-AC-61")]
    #[implements("FR-226-AC-9")]
    #[implements("FR-1051-AC-43")]
    fn over_model_of(
        mut request: ModelSimulationRequest<'a>,
        model: &str,
        skip_other_models: bool,
        cancel: Option<&filament_exact::Cancel>,
        initial: InitialSet,
    ) -> Result<Self, AdmissionFailure> {
        let selected = Self::select_model(&request, model)?;
        let sources = request.input.source_packages;
        request
            .input
            .prepare_normalized_models(request.packages, request.limits.normalization)?;
        let others = if skip_other_models {
            Some(StateModel::from_prepared_models(
                request.input.model_inputs(),
                request.input.types,
                request
                    .input
                    .normalized_models()
                    .ok_or_else(|| fault("missing-prepared-model-owners"))?,
            )?)
        } else {
            None
        };
        Self::over_with_initial_set(
            request,
            fsl_semantics::model::observation::ModelSelections::new(&selected, sources),
            cancel,
            others.as_ref(),
            initial,
        )
    }

    fn over(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        cancel: Option<&filament_exact::Cancel>,
        other_models: Option<&StateModel>,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_with_initial_set(
            request,
            selections,
            cancel,
            other_models,
            InitialSet::Snapshots,
        )
    }

    fn over_with_initial_set(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        cancel: Option<&filament_exact::Cancel>,
        other_models: Option<&StateModel>,
        initial: InitialSet,
    ) -> Result<Self, AdmissionFailure> {
        let system =
            Self::over_without_replay(request, selections, cancel, other_models, None, initial)?;
        system.check_rewards_with_cancel(cancel)?;
        Ok(system)
    }

    fn over_without_replay(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        cancel: Option<&filament_exact::Cancel>,
        other_models: Option<&StateModel>,
        probability_work: Option<filament_exact::WorkScope>,
        initial_set: InitialSet,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_scoped(
            request,
            selections,
            cancel,
            other_models,
            probability_work,
            initial_set,
            None,
        )
        .map_err(|failure| match failure {
            FiniteReplayAdmissionError::Admission(original) => original,
            FiniteReplayAdmissionError::Setup(_) => fault("no-replay-charge-without-item"),
        })
    }

    #[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
    #[implements("FR-921-AC-29")]
    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    #[implements("FR-226-AC-13")]
    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-255-AC-70", "FR-941-AC-16")]
    #[implements("FR-230-AC-78")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn over_scoped(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        cancel: Option<&filament_exact::Cancel>,
        other_models: Option<&StateModel>,
        probability_work: Option<filament_exact::WorkScope>,
        initial_set: InitialSet,
        replay: Option<&plan_ledger::PlanLedger>,
    ) -> Result<Self, FiniteReplayAdmissionError> {
        let mut meter = replay.map(plan_ledger::PlanLedger::meter);
        let budget = meter.as_deref_mut().map(finite_replay::SetupBudget::new);
        if let Some(budget) = &budget {
            finite_replay::admit_copy(budget, &request.universes, &request.initial)?;
        }
        let visit = || -> Result<(), crate::automaton::PolicyStateError> {
            match &budget {
                Some(budget) => budget.work(1),
                None => Ok(()),
            }
        };
        let mut worker_request = request.clone();
        let (worker_selections, worker_other_populations) =
            worker_selection_inputs(selections, other_models);
        let mut input = request.input;
        input.prepare_normalized_models(request.packages, request.limits.normalization)?;
        worker_request.input = input.clone();
        let types = input.types;
        let only = selections.selections();
        let selections = match input.clock_declarations {
            Some(table) => selections.with_clock_declaration_table(table),
            None => selections,
        };
        let original_package_owner = input.operation_package_owner()?;
        let clock_size_places = clock_size::selected_places(&input);
        let normalized_models = required_normalized_models(&input)?;
        let model = match original_package_owner {
            Some(owner) => AdmittedModel::Package(
                owner
                    .package()
                    .prepare_protocol_model_with_retained_normalized_models(
                        owner.refinement_world_owner(),
                        selections,
                        normalized_models,
                    )?,
            ),
            None => match input.source_package() {
                Some(source) if std::ptr::eq(types, source.checked().scope().types()) => {
                    AdmittedModel::Source(
                        fsl_package_read::bare::state_model_with_population_domains_and_type_owner(
                            selections,
                            source.shared_graph(),
                            normalized_models,
                        )?,
                    )
                }
                _ => AdmittedModel::Source(
                    fsl_package_read::bare::state_model_with_population_domains(
                        selections,
                        types,
                        normalized_models,
                    )?,
                ),
            },
        };
        let populations = model.populations();
        let other_populations = worker_other_populations.as_deref().unwrap_or_default();

        let universes = finite_replay::admit_universes(
            request.universes,
            &populations,
            other_populations,
            visit,
        )?;

        let initial_domain = initial_set == InitialSet::Domain && request.initial.is_empty();
        let mut initial = Vec::new();
        let snapshot_clock_shapes: Vec<_> = clock_size_places
            .iter()
            .filter(|selected| selected.needs_snapshot_shape() || selected.needs_snapshot_map())
            .map(
                |selected| fsl_semantics::model::observation::ClockSnapshotShape {
                    owner: selected.field.owner(),
                    path: selected.field.path(),
                    presence: selected.field.presence_bit(),
                    cell: &selected.cell,
                },
            )
            .collect();
        for document in &request.initial {
            visit()?;
            let (state, anchor, environment) = if snapshot_clock_shapes.is_empty() {
                match other_models {
                    Some(all_models) => model.admit_initial_scoped_with_origins(
                        all_models,
                        request.snapshots,
                        document,
                        request.limits.observation,
                    ),
                    None => model.admit_initial_with_origins(
                        request.snapshots,
                        document,
                        request.limits.observation,
                    ),
                }
            } else {
                model.admit_initial_with_clock_shapes(
                    other_models,
                    request.snapshots,
                    document,
                    request.limits.observation,
                    &snapshot_clock_shapes,
                )
            }?;
            for population in universes.keys() {
                visit()?;
                if !state.populations.contains_key(population) {
                    return Err(AdmissionFailure::Incomplete(Box::new(record(
                        Code::IncompletePopulation,
                        "incomplete-scope",
                        &[("population", population.node.clone())],
                    )))
                    .into());
                }
            }
            for (population, objects) in &state.populations {
                visit()?;
                let Some(keys) = universes.get(population) else {
                    continue;
                };
                'objects: for key in objects.keys() {
                    visit()?;
                    for held in keys {
                        visit()?;
                        if held.as_str() == key.as_ref() {
                            continue 'objects;
                        }
                    }
                    return Err(refused(
                        Code::InvalidRuntimeInput,
                        "invalid-value",
                        &[
                            ("population", population.node.clone()),
                            ("object", key.to_string()),
                        ],
                    )
                    .into());
                }
            }
            initial.push(ModelSimState::anchored_admitted(state, anchor, environment));
        }

        if initial_domain {
            let mut supplied_types = BTreeMap::new();
            for reference in request.snapshots.keys() {
                let (environment, _) = fsl_semantics::model::observation::admit_current_snapshot(
                    selections,
                    types,
                    request.packages,
                    request.limits.normalization,
                    request.snapshots,
                    reference,
                    request.limits.observation,
                )?;
                for population in &populations {
                    for object in environment
                        .population_members(
                            &fsl_semantics::model::key::PopulationKey::from_declaration(
                                &population.key,
                            ),
                        )
                        .into_iter()
                        .flatten()
                    {
                        let Some(type_key) = model.type_key(object.object_type().clone()) else {
                            return Err(fault("admitted-universe-object-type").into());
                        };
                        let key = (population.key.clone(), object.object().as_str().to_owned());
                        if supplied_types
                            .insert(key, type_key.clone())
                            .is_some_and(|previous| previous != *type_key)
                        {
                            return Err(refused(
                                Code::InvalidRuntimeInput,
                                "conflicting-identity",
                                &[("object", object.object().as_str().to_owned())],
                            )
                            .into());
                        }
                    }
                }
            }
            initial.push(initial_domain::basis(
                &populations,
                &universes,
                &supplied_types,
            )?);
        }

        // Before reference bindings or any instance is formed: otherwise one
        // reference could denote different objects depending on which
        // population or initial snapshot supplied the row.
        let (admitted_types, split_identities) = admitted_types(&model, &universes, &initial)?;

        let reference_bindings = if let Some(package) = input.source_package() {
            match ReferenceBindings::bind(
                package.checked(),
                &model,
                types,
                &populations,
                &universes,
                &initial,
            ) {
                Ok(bindings) => bindings,
                // A claim over the split key refuses it before it reads a
                // literal, so a literal that cannot bind does not preempt it.
                Err(_) if !split_identities.is_empty() => ReferenceBindings::default(),
                Err(failure) => return Err(failure.into()),
            }
        } else {
            ReferenceBindings::default()
        };

        let mut fields = BTreeMap::new();
        let mut applications = BTreeMap::new();
        for declaration in types.object_types() {
            let identity = declaration.key();
            let Some(type_key) = model.type_key(identity.clone()).cloned() else {
                continue;
            };
            let declared = model
                .fields_shared(&type_key)?
                .ok_or_else(|| fault("type-fields"))?;
            fields.insert(type_key, declared);
            applications.insert(
                identity.clone(),
                Self::applications_of(input.types, input.operations, &model, identity)?,
            );
        }

        // FR-120-AC-26, FR-230 "Initial element count": a collection of bare
        // clocks holds no data, so its element count is an eval-side member
        // of each object's state, `[min, max]` (a `Set` or `OrderedSet` at
        // most 1), rooted, enumerated and read by the slot places like a
        // field. It is in no written or admitted document. An initial state
        // ranges over every count; with no declared maximum, the timed
        // subject ranges it up to `max_clocks` (`TimedSystem::initial`).
        let mut counts: Vec<ClockCount> = Vec::new();
        for timed in input.timed_models {
            for clock in timed.clocks() {
                let [filament_checked::model::timed::ClockPlaceStep::Field(name), filament_checked::model::timed::ClockPlaceStep::Slot(shape)] =
                    clock.path()
                else {
                    continue;
                };
                // A set's elements differ in their data part, which a bare
                // clock lacks (FR-120's `p` = 1).
                let max = if shape.unique() {
                    Some((*shape).max().unwrap_or(1).min(1))
                } else {
                    (*shape).max()
                };
                // FR-230 "Presence bit", FR-230-AC-41/42: a
                // `Sequence<Option<Clock>>` holds one presence bit for each
                // element, so its member is the sequence of the bits, whose
                // length is the count.
                let value_type = match max {
                    Some(max) if clock.presence_bit() => {
                        ValueType::collection(filament_exact::CollectionType::new(
                            filament_exact::CollectionKind::Sequence,
                            ValueType::Boolean,
                            filament_exact::CardinalityBound::new((*shape).min().min(max), max)
                                .ok(),
                        ))
                    }
                    Some(max) => filament_exact::IntegerInterval::new(
                        filament_exact::Integer::from((*shape).min().min(max)),
                        filament_exact::Integer::from(max),
                    )
                    .map(ValueType::Int)
                    .unwrap_or(ValueType::Integer),
                    None => ValueType::Integer,
                };
                // The owner and every object type below it holds the count.
                for (type_key, declared) in &fields {
                    let below = model
                        .type_identity(type_key)
                        .is_some_and(|identity| types.conforms(identity, clock.owner().clone()));
                    let held = declared.iter().any(|field| field.key == *clock.field())
                        || counts.iter().any(|(key, field, _, _)| {
                            key == type_key && field.key == *clock.field()
                        });
                    if !below || held {
                        continue;
                    }
                    counts.push((
                        type_key.clone(),
                        StateField {
                            key: clock.field().clone(),
                            name: name.clone(),
                            value_type: value_type.clone(),
                            optional: false,
                        },
                        (*shape).min(),
                        max,
                    ));
                }
            }
        }
        let nested_counts = nested_shape::register(&input, &model, &mut fields, &mut counts);
        // FR-230 "Presence bit": an `Option<Clock>` field holds no data, so
        // its presence is an eval-side Boolean member of each object's
        // state, rooted and enumerated like a field; an initial state
        // ranges over absent and present.
        let mut bits: Vec<(DeclarationKey, StateField)> = Vec::new();
        for timed in input.timed_models {
            for clock in timed.clocks() {
                let (true, [filament_checked::model::timed::ClockPlaceStep::Field(name)]) =
                    (clock.presence_bit(), clock.path())
                else {
                    continue;
                };
                for (type_key, declared) in &fields {
                    let below = model
                        .type_identity(type_key)
                        .is_some_and(|identity| types.conforms(identity, clock.owner().clone()));
                    let held = declared.iter().any(|field| field.key == *clock.field())
                        || bits
                            .iter()
                            .any(|(key, field)| key == type_key && field.key == *clock.field());
                    if !below || held {
                        continue;
                    }
                    bits.push((
                        type_key.clone(),
                        StateField {
                            key: clock.field().clone(),
                            name: name.clone(),
                            value_type: ValueType::Boolean,
                            optional: false,
                        },
                    ));
                }
            }
        }
        for (type_key, field) in &bits {
            if let Some(declared) = fields.get_mut(type_key) {
                std::sync::Arc::make_mut(declared).push(field.clone());
            }
        }
        let mut initial_stages = clock_count_stages(
            &counts,
            &clock_size_places,
            types,
            !nested_counts.is_empty(),
        );
        for (type_key, field) in &bits {
            initial_stages.push(InitialStage {
                type_key: type_key.clone(),
                field: field.key.clone(),
                values: domain::Domain::Boolean,
            });
        }

        let authored_record_orders = model.record_orders();
        let record_orders = domain::record_orders(types, &authored_record_orders);
        let clock_size_record_orders = if clock_size_places
            .iter()
            .any(clock_size::SelectedPlace::needs_snapshot_shape)
        {
            authored_record_orders
        } else {
            BTreeMap::new()
        };
        let tuple_positions = model.tuple_data_positions();
        let mut member_bounds = model.member_bounds();
        member_bounds.sort_by(|left, right| left.constraint.cmp(&right.constraint));
        // A field's bounds, read on each state; a parameter's and a result's
        // are read where an invocation supplies them.
        member_bounds.retain(|bound| {
            fields
                .values()
                .flat_map(|fields| fields.iter())
                .any(|field| field.key == bound.member)
        });
        input
            .terminals
            .as_ref()
            .map_err(|_| fault("terminal-nodes-resolve"))?;
        let clauses = Self::clauses_of(&input.state_clauses)?;
        let probabilistic = probabilistic::Tables::of(
            input.probabilistic,
            input.source_probabilistic,
            input.read_rewards,
        )?;
        let system = Self {
            identity: input.operation_identity_limits(),
            output_admission: std::sync::Mutex::new(OutputAdmission::new(OutputAdmissionLimits {
                work_units: worker_request.limits.meter.work_units,
                output_bytes: emit_limit_values(&worker_request.limits.emit).0,
            })),
            worker_request,
            worker_selections,
            worker_other_populations,
            worker_initial_set: initial_set,
            over: match only {
                [only] => Some(only.identity.clone()),
                _ => None,
            },
            types,
            operations: input.operations,
            input,
            clauses,
            model,
            original_package_owner,
            universes,
            initial_base: initial,
            initial_domain,
            initial_stages,
            #[cfg(feature = "test-support")]
            generated_initial: std::sync::atomic::AtomicU64::new(0),
            initial_all: std::sync::OnceLock::new(),
            initial_generation: std::sync::Mutex::new(()),
            precheck_observation: std::sync::OnceLock::new(),
            precheck_generation: std::sync::Mutex::new(()),
            precheck_native_facts: std::sync::OnceLock::new(),
            precheck_native_observation: std::sync::OnceLock::new(),
            packed_layout: std::sync::OnceLock::new(),
            reference_bindings,
            admitted_types,
            split_identities,
            applications,
            fields,
            populations,
            limits: request.limits.expansion,
            meter: request.limits.meter,
            probability_cancel: probability_work.as_ref().and(cancel.cloned()),
            replay_denial: replay.map(|_| std::sync::OnceLock::new()),
            diagnostic_budget: None,
            probability_work,
            probability_admission: std::sync::Mutex::new(None),
            shared_meter: plan_ledger::PlanLedger::initial_shared_meter(
                replay,
                request.limits.meter,
            ),
            shared_accounting: std::sync::atomic::AtomicBool::new(replay.is_some()),
            plan_evaluation_epoch: std::sync::atomic::AtomicU64::new(0),
            shared_limits: std::sync::Mutex::new(request.limits.meter),
            request_cancel: std::sync::Mutex::new(replay.and(cancel.cloned())),
            footprints: footprints::FootprintCache::default(),
            declaring: std::sync::Mutex::default(),
            key_names: encode::KeyNames::default(),
            max_value_bits: std::sync::atomic::AtomicU8::new(0),
            tester_quantities: std::sync::atomic::AtomicBool::new(false),
            proof_integer_ranges: BTreeMap::new(),
            value_bound_cuts: std::sync::Mutex::new(Vec::new()),
            cut_capture: std::sync::Mutex::new(None),
            canonical: encode::Canonicalizer::default(),
            transition_keys: std::sync::Mutex::default(),
            symmetry_populations: symmetry::PreparedPopulations::default(),
            #[cfg(feature = "test-support")]
            canonical_encodes: std::sync::atomic::AtomicU64::new(0),
            probabilistic,
            member_bounds,
            record_orders,
            clock_size_record_orders,
            tuple_positions,
            clock_counts: counts,
            nested_counts,
            clock_size_places,
            clock_bits: bits,
            clock_candidates: Default::default(),
            bounded: std::sync::OnceLock::new(),
        };
        Ok(system)
    }

    /// The RFC 8785 key bytes and `filament.simulation.state-key/v1` state key of
    /// `state`, under the caller's identity byte bound.
    ///
    /// # Errors
    ///
    /// [`fsl_foundation::diagnostic::EncodingRefusal`] when the key has no RFC 8785
    /// encoding under the supplied bound.
    #[implements("FR-262-AC-2")]
    #[implements("FR-259-AC-3")]
    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn state_key(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), fsl_foundation::diagnostic::EncodingRefusal>
    {
        let key = self.canonical_state_key_ref_with_identity(state, identity)?;
        Ok((key.as_bytes().to_vec(), key.clone()))
    }

    /// The immutable layout derived from this system's checked populations
    /// and effective field types, when every state component has a finite
    /// scalar representation.
    #[implements("FR-101-AC-21")]
    pub fn packed_layout(&self) -> Option<std::sync::Arc<PackedLayout>> {
        self.packed_layout
            .get_or_init(|| {
                let mut references = BTreeMap::<EffectiveId, Vec<ObjectReference>>::new();
                for population in &self.populations {
                    let Some(objects) = self.universes.get(&population.key) else {
                        continue;
                    };
                    for type_key in &population.member_types {
                        let Some(target) = self.model.type_identity(type_key) else {
                            continue;
                        };
                        let values = references.entry(target).or_default();
                        for object in objects {
                            let Ok(reference) = self.model.object_reference(type_key, object)
                            else {
                                continue;
                            };
                            if !values.contains(&reference) {
                                values.push(reference);
                            }
                        }
                    }
                }
                PackedLayout::new(
                    &self.populations,
                    &self.universes,
                    &self.fields,
                    &references,
                )
                .map(std::sync::Arc::new)
            })
            .clone()
    }

    /// Pack `state` under the system's checked finite layout.
    #[implements("FR-101-AC-21")]
    pub fn pack_state(&self, state: &ModelSimState) -> Option<PackedModelState> {
        self.packed_layout()?.pack(state.state())
    }

    /// Reconstruct the canonical RFC 8785 state key from a packed state.
    #[implements("FR-101-AC-21")]
    pub fn packed_state_key(
        &self,
        packed: &PackedModelState,
    ) -> Option<crate::simulation::StateKey> {
        let state = self.packed_layout()?.unpack(packed)?;
        self.encode_state_key(&state, identity_limits()).ok()
    }

    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn encode_state_key(
        &self,
        state: &fsl_semantics::model::state::ModelState,
        identity: IdentityLimits,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        #[cfg(feature = "test-support")]
        self.canonical_encodes
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(feature = "engine-probe")]
        self.record_work(probe::ModelWorkEvent::RawStateEncode, 1);
        let encoded =
            encode::bounded::unmetered_model_bytes(&self.model, state, self.typing(), identity);
        let bytes = encoded.map_err(|error| match error {
            ModelKeyError::Encoding(refusal) => refusal,
            ModelKeyError::Unsupported(reason) => {
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(reason.to_owned())
            }
            ModelKeyError::SizeOverflow => fsl_foundation::diagnostic::EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::setting::Setting::IdentityInputBytes,
                    identity.input_bytes,
                    u128::MAX,
                ),
            ),
            ModelKeyError::Origins(_)
            | ModelKeyError::Transition(_)
            | ModelKeyError::TransitionIdentity(_) => {
                unreachable!("raw state encoding does not construct origins or model transitions")
            }
            ModelKeyError::Denied | ModelKeyError::Cancelled(_) | ModelKeyError::Fault(_) => {
                unreachable!(
                    "an unmetered state key has no caller admission or cancellation source"
                )
            }
        })?;
        Ok(crate::simulation::StateKey::from_canonical_bytes(bytes))
    }

    /// Copy only this state's owned storage under original caller admission.
    /// Immutable model populations and structural identity Arcs stay shared.
    ///
    /// # Errors
    /// Original storage, work, integer representation and cancellation refusals.
    #[implements("FR-204-AC-45")]
    pub fn clone_state_with_budget(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<ModelSimState, ModelKeyError> {
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = key_budget::admit_state_clone(state, Some(&scope)).map(|()| state.clone());
        scope.finish_key(result)
    }

    /// Write an admitted typed value using this model's original typing owner.
    ///
    /// # Errors
    /// Original identity, work, storage and cancellation refusals.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn write_value_with_budget<S: filament_canonical::Sink + ?Sized>(
        &self,
        value: &Value,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), ModelKeyError> {
        encode::write_value_into(value, self.typing(), identity, budget, cancel, writer)
    }

    /// Resolve only a genuine admitted population member, cloning its stored
    /// identity after the existing reference-copy owner grants the allocation.
    /// Unknown or ambiguous labels, foreign types and unheld identities return None.
    ///
    /// # Errors
    /// Original work, storage and cancellation refusals.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn recording_reference_with_budget(
        &self,
        population: &PopulationKey,
        key: &str,
        declared: &EffectiveId,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<ObjectReference>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = (|| {
            // Labels are compared against complete original declaration text;
            // no segment splitting or suffix matching creates a binding.
            let mut selected = None;
            let mut populations = self.populations.iter();
            loop {
                scope.work(1)?;
                let Some(candidate) = populations.next() else {
                    break;
                };
                if scope
                    .compare(
                        candidate.key.node.as_bytes(),
                        population.as_str().as_bytes(),
                    )?
                    .is_eq()
                {
                    if selected.is_some() {
                        return Ok(None);
                    }
                    selected = Some(candidate);
                }
            }
            let Some(selected) = selected else {
                return Ok(None);
            };
            let Some(actual_key) = self.recording_population_key(selected, key, &scope)? else {
                return Ok(None);
            };
            let held = self.recording_reference_components(
                selected,
                actual_key,
                declared,
                &scope,
                |_, _| Ok(true),
            )?;
            let Some((universe, actual)) = held else {
                return Ok(None);
            };
            key_budget::admit_reference_components_clone(actual, actual_key, Some(&scope))?;
            // All three components originate in original admitted metadata. The
            // existing copy owner grants the Box/owner-chain/text allocations.
            let object = filament_exact::ObjectId::new(actual_key.to_owned())
                .expect("an original admitted object key is nonempty");
            Ok(Some(ObjectReference::new(
                universe.clone(),
                actual.clone(),
                object,
            )))
        })();
        scope.finish_key(result)
    }

    /// Check a borrowed caller root against this model's original admitted objects.
    ///
    /// All three identity components must match one original member. Population
    /// names are read only from this owner; the supplied root creates no binding.
    /// No reference or identity component is copied by this operation.
    ///
    /// # Errors
    /// Original caller work, storage, allocation or cancellation refusals.
    #[implements("FR-896-AC-12", "FR-895-AC-57", "FR-895-AC-58")]
    pub fn recording_root_reference_with_budget(
        &self,
        reference: &ObjectReference,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<bool, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = (|| {
            let mut populations = self.populations.iter();
            loop {
                scope.work(1)?;
                let Some(selected) = populations.next() else {
                    return Ok(false);
                };
                let Some(actual_key) =
                    self.recording_population_key(selected, reference.object().as_str(), &scope)?
                else {
                    continue;
                };
                let held = self.recording_reference_components(
                    selected,
                    actual_key,
                    reference.object_type(),
                    &scope,
                    |universe, actual| {
                        let mut before =
                            |request| Self::recording_reference_funding(&scope, request);
                        let universe_order = universe
                            .root_type()
                            .compare_with_funding(reference.universe().root_type(), &mut before)
                            .map_err(|error| {
                                Self::recording_reference_comparison_error(&scope, error)
                            })?;
                        if universe_order.is_ne() {
                            return Ok(false);
                        }
                        actual
                            .compare_with_funding(reference.object_type(), &mut before)
                            .map(std::cmp::Ordering::is_eq)
                            .map_err(|error| {
                                Self::recording_reference_comparison_error(&scope, error)
                            })
                    },
                )?;
                if held.is_some() {
                    return Ok(true);
                }
            }
        })();
        scope.finish_key(result)
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn recording_reference_funding(
        scope: &key_budget::KeyScope<'_>,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), crate::simulation::ExpansionStop> {
        use key_budget::KeyPolicy;
        match request {
            filament_exact::ValueFundingRequest::Work { units } => scope.work(units),
            filament_exact::ValueFundingRequest::Reserve { bytes } => scope.admit(bytes),
            // Borrowed type and identity comparison initializes no owned payload.
            _ => Err(scope.fail(ModelKeyError::Unsupported("owned conformance projection"))),
        }
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn recording_reference_comparison_error(
        scope: &key_budget::KeyScope<'_>,
        error: filament_exact::ValueFundingError<crate::simulation::ExpansionStop>,
    ) -> crate::simulation::ExpansionStop {
        use key_budget::KeyPolicy;
        match error {
            filament_exact::IdentityCopyError::Policy(error) => error,
            filament_exact::IdentityCopyError::Allocation { requested } => {
                scope.fail(ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ))
            }
            filament_exact::IdentityCopyError::Capacity { .. } => {
                scope.fail(ModelKeyError::SizeOverflow)
            }
        }
    }

    #[implements("FR-895-AC-56", "FR-895-AC-57", "FR-896-AC-12")]
    fn recording_population_key<'m>(
        &'m self,
        selected: &fsl_semantics::model::state::StatePopulation,
        key: &str,
        scope: &key_budget::KeyScope<'_>,
    ) -> Result<Option<&'m str>, crate::simulation::ExpansionStop> {
        use key_budget::KeyPolicy;
        let mut members = None;
        let mut universes = self.universes.iter();
        loop {
            scope.work(1)?;
            let Some((candidate, keys)) = universes.next() else {
                break;
            };
            if scope
                .compare(
                    candidate.package.as_bytes(),
                    selected.key.package.as_bytes(),
                )?
                .is_eq()
                && scope
                    .compare(candidate.node.as_bytes(), selected.key.node.as_bytes())?
                    .is_eq()
            {
                members = Some(keys);
                break;
            }
        }
        let Some(members) = members else {
            return Ok(None);
        };
        let mut actual_key = None;
        let mut keys = members.iter();
        loop {
            scope.work(1)?;
            let Some(candidate) = keys.next() else { break };
            if scope.compare(candidate.as_bytes(), key.as_bytes())?.is_eq() {
                actual_key = Some(candidate.as_str());
                break;
            }
        }
        let Some(actual_key) = actual_key else {
            return Ok(None);
        };
        Ok(Some(actual_key))
    }

    #[implements("FR-895-AC-56", "FR-895-AC-57", "FR-896-AC-12")]
    fn recording_reference_components<'m>(
        &'m self,
        selected: &fsl_semantics::model::state::StatePopulation,
        actual_key: &str,
        declared: &EffectiveId,
        scope: &key_budget::KeyScope<'_>,
        mut accept: impl FnMut(
            &UniverseId,
            &EffectiveId,
        ) -> Result<bool, crate::simulation::ExpansionStop>,
    ) -> Result<Option<(&'m UniverseId, &'m EffectiveId)>, crate::simulation::ExpansionStop> {
        use key_budget::KeyPolicy;
        let conforms = |actual: &EffectiveId, expected: &EffectiveId| {
            self.types
                .conforms_with_funding_ref(actual, expected, &mut |request| {
                    Self::recording_reference_funding(scope, request)
                })
                .map_err(|error| match error {
                    filament_semantic_value::declaration::AdmissionWorkError::Caller(error) => {
                        error
                    }
                    filament_semantic_value::declaration::AdmissionWorkError::Environment(_) => {
                        scope.fail(ModelKeyError::Unsupported(
                            "native reference type admission",
                        ))
                    }
                })
        };
        let mut covered =
            |actual_type: &DeclarationKey,
             universe: &UniverseId|
             -> Result<Option<&EffectiveId>, crate::simulation::ExpansionStop> {
                let Some(actual) = self
                    .model
                    .type_identity_with_work(actual_type, &mut |units| scope.work(units))?
                else {
                    return Ok(None);
                };
                if !accept(universe, actual)? {
                    return Ok(None);
                }
                if !conforms(actual, declared)? {
                    return Ok(None);
                }
                let mut member_types = selected.member_types.iter();
                loop {
                    scope.work(1)?;
                    let Some(member_type) = member_types.next() else {
                        return Ok(None);
                    };
                    let Some(member_type) = self
                        .model
                        .type_identity_with_work(member_type, &mut |units| scope.work(units))?
                    else {
                        continue;
                    };
                    if conforms(actual, member_type)? {
                        return Ok(Some(actual));
                    }
                }
            };
        let mut held = None;
        let mut admitted = self.admitted_types.iter();
        loop {
            scope.work(1)?;
            let Some(((universe, member), actual_type)) = admitted.next() else {
                break;
            };
            if !scope
                .compare(member.as_bytes(), actual_key.as_bytes())?
                .is_eq()
            {
                continue;
            }
            if let Some(actual) = covered(actual_type, universe)? {
                if held.is_some() {
                    return Ok(None);
                }
                held = Some((universe, actual));
            }
        }
        let mut split = self.split_identities.iter();
        loop {
            scope.work(1)?;
            let Some(((universe, member), records)) = split.next() else {
                break;
            };
            if !scope
                .compare(member.as_bytes(), actual_key.as_bytes())?
                .is_eq()
            {
                continue;
            }
            let mut records = records.iter();
            loop {
                scope.work(1)?;
                let Some((population, actual_type)) = records.next() else {
                    break;
                };
                if !scope
                    .compare(
                        population.package.as_bytes(),
                        selected.key.package.as_bytes(),
                    )?
                    .is_eq()
                    || !scope
                        .compare(population.node.as_bytes(), selected.key.node.as_bytes())?
                        .is_eq()
                {
                    continue;
                }
                if let Some(actual) = covered(actual_type, universe)? {
                    if held.is_some() {
                        return Ok(None);
                    }
                    held = Some((universe, actual));
                }
            }
        }
        Ok(held)
    }

    /// Copy an existing reference after admitting its owned identity storage.
    /// Structural NodeKey Arcs remain shared as in ordinary Clone.
    ///
    /// # Errors
    /// Original caller storage, work and cancellation refusals. As with the
    /// other native copy adapters, admission precedes ordinary Clone; this
    /// method does not turn its host allocations into fallible allocations.
    #[implements("FR-204-AC-45")]
    pub fn clone_reference_with_budget(
        &self,
        reference: &ObjectReference,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<ObjectReference, ModelKeyError> {
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result =
            key_budget::admit_reference_clone(reference, Some(&scope)).map(|()| reference.clone());
        scope.finish_key(result)
    }

    /// Copy a transition's complete operation, receiver and ordered argument texts
    /// under the caller's original admission.
    ///
    /// # Errors
    /// Original caller storage, work and cancellation refusals. Admission
    /// precedes ordinary Clone; its host allocations remain infallible.
    #[implements("FR-204-AC-45")]
    pub fn clone_transition_with_budget(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_semantic_value::model_transition::ModelTransition, ModelKeyError> {
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = key_budget::admit_transition_clone(transition, Some(&scope))
            .map(|()| transition.clone());
        scope.finish_key(result)
    }

    /// Copy an existing value's owned payloads; immutable value Arcs remain shared.
    ///
    /// # Errors
    /// Original storage, work, integer representation and cancellation refusals.
    #[implements("FR-204-AC-45")]
    pub fn clone_value_with_budget(
        &self,
        value: &filament_exact::Value,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_exact::Value, ModelKeyError> {
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = key_budget::admit_value_clone(value, Some(&scope)).map(|()| value.clone());
        scope.finish_key(result)
    }

    /// Copy an existing exact rational after admission of its two owned integers.
    ///
    /// # Errors
    /// Original storage, work, integer representation and cancellation refusals.
    #[implements("FR-204-AC-45")]
    pub fn clone_rational_with_budget(
        &self,
        value: &filament_exact::Rational,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_exact::Rational, ModelKeyError> {
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = key_budget::admit_rational_clone(value, Some(&scope)).map(|()| value.clone());
        scope.finish_key(result)
    }

    /// Start an invocation-local encoder for immutable native key fragments.
    /// The caller lends the same original budget/cancellation on every encode.
    /// # Errors
    /// Original caller work or cancellation denial during construction.
    #[implements("FR-120-AC-42")]
    pub fn state_key_encoder<'s>(
        &'s self,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<ModelKeyEncoder<'s, 'a>, ModelKeyError> {
        ModelKeyEncoder::new(self, identity, budget, cancel)
    }

    /// Canonical raw model identity bytes under cumulative caller admission.
    ///
    /// `identity` bounds raw identity bytes, independently of any certificate
    /// transport limit. The budget and original cancellation token are shared
    /// across calls; this method makes no duplicate state-key buffer. This
    /// compatibility entry does not select declared emitted-result admission;
    /// that caller uses [`Self::state_key_bytes_with_purpose`] explicitly.
    ///
    /// # Errors
    /// [`ModelKeyError`] preserves caller denial, cancellation, identity byte
    /// refusal and actual allocation failure separately.
    #[implements("FR-262-AC-2")]
    #[implements("FR-120-AC-4")]
    #[implements("FR-120-AC-42")]
    pub fn state_key_bytes_with_budget(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        self.state_key_bytes_with_purpose(
            state,
            identity,
            ModelKeyPurpose::Temporary(budget),
            cancel,
        )
    }

    /// Encode the same original key with an explicit final-output purpose.
    ///
    /// Temporary output keeps the supplied physical policy and performs no
    /// declared result admission. Emitted output requires that callback on the
    /// same actual budget before each final sink append, including spare capacity.
    ///
    /// # Errors
    /// The original key, caller-admission, cancellation or native allocation error.
    #[implements("FR-120-AC-42")]
    pub fn state_key_bytes_with_purpose(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        purpose: ModelKeyPurpose<'_>,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        #[cfg(feature = "engine-probe")]
        self.record_work(probe::ModelWorkEvent::BudgetedStateEncode, 1);
        encode::bounded::model_bytes_with_purpose(
            &self.model,
            state.state(),
            self.typing(),
            identity,
            purpose,
            cancel,
        )
    }

    /// The full canonical state key used by the FR-101 simulator.
    pub(crate) fn canonical_state_key(
        &self,
        state: &ModelSimState,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.canonical_state_key_ref(state).cloned()
    }

    #[implements("FR-101-AC-2")]
    pub(crate) fn canonical_state_key_ref<'s>(
        &self,
        state: &'s ModelSimState,
    ) -> Result<&'s crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.canonical_state_key_ref_with_identity(state, self.identity_limits())
    }

    /// Borrow the state's one complete canonical key under this caller allowance.
    /// Failed cold encodes never publish a memo, and warm reads recheck the bound.
    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-101-AC-2")]
    pub(crate) fn canonical_state_key_ref_with_identity<'s>(
        &self,
        state: &'s ModelSimState,
        identity: IdentityLimits,
    ) -> Result<&'s crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        let key = state.memoized_key(|state| self.encode_state_key(state, identity))?;
        let actual = u128::try_from(key.as_bytes().len()).unwrap_or(u128::MAX);
        if actual > u128::from(identity.input_bytes) {
            // Re-admit through the writer so a warm refusal reports the same
            // first denied write as a cold encode under this allowance.
            return self.encode_state_key(state.state(), identity).map(|_| key);
        }
        Ok(key)
    }

    /// Raw state encodes performed by the unmetered identity provider,
    /// including refused attempts. Warm immutable-state memo reads perform no encode.
    #[cfg(feature = "test-support")]
    pub fn canonical_encode_count(&self) -> u64 {
        self.canonical_encodes
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Result units admitted by this run's optional model-result retention.
    #[cfg(feature = "test-support")]
    pub fn optional_result_retention_units(&self) -> u64 {
        self.transition_keys
            .lock()
            .expect("transition key cache lock")
            .retained
            .as_ref()
            .map_or(0, |meter| {
                meter.consumed(filament_exact::LimitKind::ResultUnits)
            })
    }

    #[cfg(feature = "engine-probe")]
    fn record_work(&self, event: probe::ModelWorkEvent, count: usize) {
        if let Some(observer) = &self.input.work_observer {
            observer.record(event, u64::try_from(count).unwrap_or(u64::MAX));
        }
    }

    /// The canonical writer of this system's keys.
    pub(crate) fn canonical(&self) -> &encode::Canonicalizer {
        &self.canonical
    }

    /// The evaluation meter limits each reading of the system starts from.
    pub fn meter_limits(&self) -> ScalarLimits {
        if self.shares_evaluation_meter() {
            *self.shared_limits.lock().expect("evaluation limits lock")
        } else {
            self.meter
        }
    }

    /// FR-101's canonical bytes of `transition`, which order successors.
    ///
    /// # Errors
    ///
    /// [`fsl_foundation::diagnostic::EncodingRefusal`] when the identity has no RFC
    /// 8785 encoding under exploration's identity limits.
    #[implements("FR-101-AC-1")]
    pub fn transition_key(
        &self,
        transition: &ModelTransition,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        let shared = self.shared_transition_key(transition)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(shared.len()).map_err(|_| {
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: shared.len(),
            }
        })?;
        bytes.extend_from_slice(&shared);
        Ok(bytes)
    }

    /// Canonical transition-order bytes, shared across occurrences of the
    /// same transition while the memo's storage allowance admits retention.
    ///
    /// # Errors
    /// The same identity refusal as [`Self::transition_key`].
    #[implements("FR-101-AC-1")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn shared_transition_key(
        &self,
        transition: &ModelTransition,
    ) -> Result<std::sync::Arc<[u8]>, fsl_foundation::diagnostic::EncodingRefusal> {
        use filament_exact::length_amount;

        let mut keys = self
            .transition_keys
            .lock()
            .expect("transition key cache lock");
        if let Some(key) = keys.entries.get(transition) {
            let actual = u128::try_from(key.len()).unwrap_or(u128::MAX);
            if actual > u128::from(self.identity_limits().input_bytes) {
                return crate::simulation::key::canonical_bytes(transition, self.identity_limits())
                    .map(|_| key.clone());
            }
            return Ok(key.clone());
        }
        #[cfg(feature = "engine-probe")]
        self.record_work(probe::ModelWorkEvent::TransitionEncode, 1);
        let bytes: std::sync::Arc<[u8]> =
            crate::simulation::key::canonical_bytes(transition, self.identity_limits())?.into();
        let units = length_amount(bytes.len())
            .saturating_add(length_amount(transition.operation().len()))
            .saturating_add(length_amount(transition.receiver().map_or(0, str::len)))
            .saturating_add(
                transition
                    .arguments()
                    .iter()
                    .fold(0_u64, |total, argument| {
                        total.saturating_add(length_amount(argument.len()))
                    }),
            )
            .saturating_add(
                length_amount(transition.arguments().len())
                    .saturating_mul(length_amount(size_of::<String>())),
            )
            .saturating_add(
                length_amount(size_of::<(ModelTransition, std::sync::Arc<[u8]>)>())
                    .saturating_mul(3),
            );
        // Memo admission has its own meter: exhausting it recomputes a key
        // rather than stopping the caller. It retains no more than one
        // default-sized identity, and respects a smaller result allowance.
        if self.retain_model_result(&mut keys, units) {
            keys.entries.insert(transition.clone(), bytes.clone());
        }
        Ok(bytes)
    }

    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-13")]
    fn retain_model_result(&self, keys: &mut TransitionKeys, units: u64) -> bool {
        use filament_exact::{Charge, ChargePoint, Meter};
        if self.diagnostic_budget.is_some() {
            return false;
        }
        let retained = keys.retained.get_or_insert_with(|| {
            let mut limits = self.meter;
            limits.result_units = limits.result_units.min(identity_limits().input_bytes);
            Meter::new(limits)
        });
        retained
            .charge(Charge::new(ChargePoint::GraphResultRetain).results(units))
            .is_ok()
    }

    fn try_retain_model_result(&self, units: u64) -> bool {
        self.retain_model_result(
            &mut self
                .transition_keys
                .lock()
                .expect("transition key cache lock"),
            units,
        )
    }

    fn model_result_room(&self) -> u64 {
        let keys = self
            .transition_keys
            .lock()
            .expect("transition key cache lock");
        let cap = self.meter.result_units.min(identity_limits().input_bytes);
        cap.saturating_sub(keys.retained.as_ref().map_or(0, |meter| {
            meter.consumed(filament_exact::LimitKind::ResultUnits)
        }))
    }

    /// Publish an optional source key only after the owning retention ledger
    /// admits its new shared storage. Encoding/refusal never escapes the memo.
    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-13")]
    fn optional_source_key<'s>(
        &self,
        state: &'s ModelSimState,
    ) -> Option<(&'s crate::simulation::StateKey, u64)> {
        if self.diagnostic_budget.is_some() {
            return None;
        }
        let admitted = std::cell::Cell::new(0_u64);
        let key = state
            .memoized_key(|state| {
                let overhead = u64::try_from(
                    size_of::<crate::simulation::StateKey>()
                        + 4 * size_of::<usize>()
                        // Arc<[u8]>'s allocation layout pads its tail to the
                        // atomic reference counts' alignment.
                        + std::mem::align_of::<std::sync::atomic::AtomicUsize>()
                        - 1,
                )
                .map_err(|_| ())?;
                let room = self.model_result_room().checked_sub(overhead).ok_or(())?;
                let key = self
                    .encode_state_key(state, identity_limits().with_input_bytes(room))
                    .map_err(|_| ())?;
                let units = u64::try_from(key.as_bytes().len())
                    .map_err(|_| ())?
                    .checked_add(overhead)
                    .ok_or(())?;
                if !self.try_retain_model_result(units) {
                    return Err(());
                }
                admitted.set(units);
                Ok(key)
            })
            .ok()?;
        Some((key, admitted.get()))
    }

    /// Expand an HP-1 subject with every satisfying operation result retained.
    /// Results participate in edge identity even when the operation, arguments
    /// and post-state coincide. Ordinary [`TransitionSystem::successors`] keeps
    /// its first-result state-reachability semantics.
    ///
    /// # Errors
    /// Stops on candidate or evaluation exhaustion or cancellation. A stopped
    /// expansion returns no partial successor set.
    pub fn relation_successors(
        &self,
        state: &ModelSimState,
        cancel: &filament_exact::Cancel,
    ) -> Result<Expansion<ModelRelationTransition, ModelSimState, ModelFinding>, ExpansionStop>
    {
        let expanded = walk::expand_relation_state(self, state, cancel)?;
        Ok(Expansion {
            successors: expanded
                .successors
                .into_iter()
                .map(|(transition, state)| {
                    let result = state.reached_by().and_then(|effect| effect.result.clone());
                    (ModelRelationTransition { transition, result }, state)
                })
                .collect(),
            findings: expanded.findings,
        })
    }

    /// FR-187's canonical order key of a scheduled identity: the canonical
    /// bytes of its transition identity without random arguments, the order
    /// of [`Self::actions`]'s identities.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the identity has no canonical encoding.
    pub fn scheduled_identity_key(
        &self,
        identity: &ScheduledIdentity,
    ) -> Result<Vec<u8>, ExpansionStop> {
        frames::identity_bytes(
            &identity.operation,
            &identity.receiver,
            &identity.arguments,
            self.typing(),
        )
    }

    /// Canonical FR-196 drawn-state identity under cumulative caller admission.
    /// The actual scheduled identity and drawn vector retain their typed values.
    ///
    /// # Errors
    /// The identity owner's original denial, cancellation or encoding failure.
    #[implements("FR-196-AC-25")]
    pub fn pending_key_bytes_with_budget(
        &self,
        scheduled: &ScheduledIdentity,
        random: &[filament_exact::Value],
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_bytes(scheduled, random, self.typing(), identity, budget, cancel)
    }

    /// Canonical drawn-state identity of a complete scheduled transition,
    /// including its concrete nonrandom clock-selector arguments.
    ///
    /// `scheduled` has already had its random arguments removed through
    /// [`Self::scheduled_transition`]. Its remaining canonical argument
    /// documents are retained without converting clock selectors to data values.
    ///
    /// # Errors
    /// The identity owner's original denial, cancellation or encoding failure.
    #[implements("FR-196-AC-25")]
    pub fn pending_transition_key_bytes_with_budget(
        &self,
        scheduled: &ModelTransition,
        random: &[filament_exact::Value],
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_transition_bytes(
            scheduled,
            random,
            self.typing(),
            identity,
            budget,
            cancel,
        )
    }

    /// Encode the original complete scheduled transition, without a draw.
    /// Opaque canonical clock-selector arguments remain unchanged.
    ///
    /// # Errors
    /// Original identity, caller storage/work, cancellation and encoding refusals.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    pub fn scheduled_transition_key_bytes_with_budget(
        &self,
        scheduled: &ModelTransition,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::scheduled_transition_bytes(scheduled, identity, budget, cancel)
    }

    /// Encode a current draw using its already admitted complete Schedule.
    /// The caller retains the Schedule of this same original invocation;
    /// this representation operation does not authenticate source membership.
    /// Random-value projection and the complete drawn body use the original
    /// pending-key codec and this caller's cumulative admission.
    ///
    /// # Errors
    /// Original canonical input, identity, caller and cancellation refusals.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    pub fn pending_schedule_key_bytes_with_budget(
        &self,
        schedule: &[u8],
        random: &[filament_exact::Value],
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_schedule_bytes(
            schedule,
            random,
            self.typing(),
            identity,
            budget,
            cancel,
        )
    }

    /// The object a transition applies to, when it names one.
    pub fn transition_receiver(transition: &ModelTransition) -> Option<ObjectReference> {
        transition.receiver().and_then(encode::parse_reference)
    }

    /// The declaration identity text of each parameter of the operation
    /// `name` declared by `declaring`, in declaration order.
    pub fn operation_parameter_identities(
        &self,
        declaring: &EffectiveId,
        name: &str,
    ) -> Option<Vec<String>> {
        let owner = self.model.type_key(declaring.clone())?;
        self.model
            .operation_declaration(owner, name)?
            .parameters
            .iter()
            .map(|parameter| encode::declaration_identity_text(&parameter.key))
            .collect()
    }

    /// FR-196's canonical `schedule` `[operation,receiver,arguments]` of
    /// `scheduled`: the schedule member of its drawn pending form.
    ///
    /// # Errors
    /// The identity owner's encoding failure.
    pub fn schedule_value(
        &self,
        scheduled: &ScheduledIdentity,
    ) -> Result<serde_json::Value, ModelKeyError> {
        let bytes = encode::bounded::pending_bytes(
            scheduled,
            &[],
            self.typing(),
            IdentityLimits::default(),
            &mut UnmeteredModelKeyBudget,
            &filament_exact::Cancel::default(),
        )?;
        let drawn: serde_json::Value =
            serde_json::from_slice(&bytes).map_err(|_| ModelKeyError::Unsupported("schedule"))?;
        drawn
            .get(1)
            .cloned()
            .ok_or(ModelKeyError::Unsupported("schedule"))
    }

    /// The operation text a transition of `operation` carries (FR-181): the
    /// declaration identity text of the operation `name` that `declaring`
    /// declares, which [`ModelTransition::operation`] returns for each of its
    /// applications. `None` when the subject's package declares no such
    /// operation on a type the subject admits. A fairness constraint covers
    /// the transitions that carry its operation's text (ADR-018 FA-1).
    pub fn operation_text(&self, declaring: EffectiveId, name: &str) -> Option<&str> {
        self.applications
            .values()
            .flatten()
            .find(|application| application.declaring == declaring && application.name == name)
            .map(|application| application.text.as_str())
    }

    /// Clear retained expansion data for this model run. The admitted
    /// application table contains immutable declarations only; successors
    /// and their per-state application results are never memoized here.
    pub(crate) fn forget_applications(&self) {}

    /// Borrow an operation's existing declaration text under the original
    /// caller's work and cancellation prefix. No declaration is cloned.
    ///
    /// # Errors
    /// The original work or cancellation refusal, before the denied visit.
    #[implements("FR-204-AC-45")]
    pub fn operation_text_with_budget(
        &self,
        declaring: &EffectiveId,
        name: &str,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<&str>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = (|| {
            let mut applications = self.applications.values().flatten();
            loop {
                scope.work(1)?;
                let Some(application) = applications.next() else {
                    return Ok(None);
                };
                if Self::operation_declaration_order(
                    &application.declaring,
                    application.name.as_str(),
                    declaring,
                    name,
                    &scope,
                )?
                .is_eq()
                {
                    return Ok(Some(application.text.as_str()));
                }
            }
        })();
        scope.finish_key(result)
    }

    /// The same canonical operation list as [`Self::operations`], with its
    /// vector and each owning effective identity copied under the caller.
    ///
    /// # Errors
    /// Original storage, work, cancellation or native allocation refusal.
    #[implements("FR-204-AC-45")]
    pub fn operations_with_budget(
        &self,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<(EffectiveId, &str, &str)>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = (|| {
            let mut operations = Vec::new();
            let mut applications = self.applications.values().flatten();
            loop {
                scope.work(1)?;
                let Some(application) = applications.next() else {
                    break;
                };
                key_budget::reserve(Some(&scope), &mut operations, 1)?;
                let declaring = application
                    .declaring
                    .try_clone_with(&mut |bytes| {
                        scope.work(u64::try_from(bytes).unwrap_or(u64::MAX).saturating_add(1))?;
                        scope.admit(bytes)
                    })
                    .map_err(|error| match error {
                        filament_exact::IdentityCopyError::Policy(stop) => stop,
                        filament_exact::IdentityCopyError::Allocation { requested } => scope.fail(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested }
                                .into(),
                        ),
                        filament_exact::IdentityCopyError::Capacity { .. } => {
                            scope.fail(ModelKeyError::SizeOverflow)
                        }
                    })?;
                operations.push((
                    declaring,
                    application.name.as_str(),
                    application.text.as_str(),
                ));
            }
            key_budget::sort(&scope, &mut operations, |left, right| {
                Self::operation_declaration_order(&left.0, left.1, &right.0, right.1, &scope)
            })?;
            let mut kept = 0;
            for at in 0..operations.len() {
                scope.work(1)?;
                if kept == 0
                    || !Self::operation_declaration_order(
                        &operations[kept - 1].0,
                        operations[kept - 1].1,
                        &operations[at].0,
                        operations[at].1,
                        &scope,
                    )?
                    .is_eq()
                {
                    operations.swap(kept, at);
                    kept += 1;
                }
            }
            operations.truncate(kept);
            Ok(operations)
        })();
        scope.finish_key(result)
    }

    /// Effective identities compare their original declaration chains, then
    /// operation names, exactly as their ordinary Ord implementations do.
    #[implements("FR-204-AC-45")]
    fn operation_declaration_order(
        left: &EffectiveId,
        left_name: &str,
        right: &EffectiveId,
        right_name: &str,
        policy: &dyn key_budget::KeyPolicy,
    ) -> Result<std::cmp::Ordering, crate::simulation::ExpansionStop> {
        let mut left = left.owner_chain().iter();
        let mut right = right.owner_chain().iter();
        loop {
            policy.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) => {
                    let package =
                        policy.compare(left.package().as_bytes(), right.package().as_bytes())?;
                    if !package.is_eq() {
                        return Ok(package);
                    }
                    let node = policy.compare(left.node().as_bytes(), right.node().as_bytes())?;
                    if !node.is_eq() {
                        return Ok(node);
                    }
                }
                (None, None) => return policy.compare(left_name.as_bytes(), right_name.as_bytes()),
                (None, Some(_)) => return Ok(std::cmp::Ordering::Less),
                (Some(_), None) => return Ok(std::cmp::Ordering::Greater),
            }
        }
    }

    /// Every transition identity of `state`, enabled or not, in canonical
    /// transition order (FR-156 "Candidates").
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the state cannot be walked or the identities
    /// exceed the candidate bound.
    pub fn transition_identities(
        &self,
        state: &ModelSimState,
    ) -> Result<Vec<ModelTransition>, ExpansionStop> {
        walk::identities_of(self, state)
    }

    /// The operation text of the operation `key` names: the text
    /// [`Self::operation_text`] gives for the operation its declaring type's
    /// declaration key and its identifier select. `None` when this subject
    /// declares no such operation, as for the operation of another alias's
    /// model.
    pub fn operation_text_of(&self, key: &OperationKey) -> Option<&str> {
        self.applications
            .values()
            .flatten()
            .find(|application| {
                application.name == key.operation.as_str()
                    && self.model.type_key(application.declaring.clone()) == Some(&key.declaring)
            })
            .map(|application| application.text.as_str())
    }

    /// The operations of the subject's types, each once: its declaring type,
    /// name, and the text its transitions carry (see
    /// [`Self::operation_text`]). They come in canonical order: by the
    /// declaring type's effective identity (not the admitted type that
    /// inherits the operation), then by name bytes, so the order depends on
    /// neither declaration order nor which type admits an operation.
    pub fn operations(&self) -> Vec<(EffectiveId, &str, &str)> {
        let mut operations: Vec<(EffectiveId, &str, &str)> = self
            .applications
            .values()
            .flatten()
            .map(|application| {
                (
                    application.declaring.clone(),
                    application.name.as_str(),
                    application.text.as_str(),
                )
            })
            .collect();
        operations.sort_by(|left, right| {
            (left.0.clone(), left.1.as_bytes()).cmp(&(right.0.clone(), right.1.as_bytes()))
        });
        operations.dedup_by(|next, kept| (next.0.clone(), next.1) == (kept.0.clone(), kept.1));
        operations
    }

    /// The operations in `identity`'s effective view (FR-103, FR-081), by name.
    fn applications_of(
        types: &TypeEnvironment,
        operations: &filament_checked::model::operation::OperationTable,
        model: &StateModel,
        identity: EffectiveId,
    ) -> Result<Vec<Application>, AdmissionFailure> {
        let mut names = BTreeSet::new();
        for declaring in types.object_types() {
            if types.conforms(identity.clone(), declaring.key()) {
                for operation in operations.declared_by(declaring.key()) {
                    names.insert(operation.name().to_owned());
                }
            }
        }
        let mut applications = Vec::new();
        for name in names {
            let filament_checked::model::operation::OperationLookup::Declared {
                declaring,
                operation,
            } = operations.resolve(types, identity.clone(), &name)
            else {
                continue;
            };
            let owner = model
                .type_key(declaring.clone())
                .ok_or_else(|| fault("operation-owner"))?;
            let key = DeclarationKey {
                package: owner.package.clone(),
                node: format!("{}/{name}", owner.node),
            };
            let text = declaration_text(&key, CanonicalLimits::new(u64::MAX))
                .map_err(|_| fault("operation-identity-text"))?;
            applications.push(Application {
                key,
                name,
                declaring,
                declaration: operation.clone(),
                text,
            });
        }
        Ok(applications)
    }

    /// The package's state clauses by kind, each kind in ascending name order.
    #[implements("FR-893-AC-6")]
    fn clauses_of(entries: &[StateClauseEntry]) -> Result<Clauses, AdmissionFailure> {
        let mut clauses = Clauses::default();
        let mut precondition_ids = BTreeSet::new();
        for clause in entries {
            let info = ClauseInfo {
                name: clause.name.clone(),
                qualified: QualifiedName::unqualified(&clause.name)
                    .map_err(|_| fault("clause-name"))?,
                identity: clause.identity.clone(),
                context: clause.context.clone(),
                operation: clause.operation.clone(),
            };
            match clause.observation {
                Observation::Current => clauses.invariants.push(info),
                Observation::Pre => {
                    precondition_ids.insert(info.identity.clone());
                    clauses.preconditions.push(info);
                }
                Observation::Post => clauses.postconditions.push(info),
            }
        }
        clauses.precondition_ids = Arc::new(precondition_ids);
        for group in [
            &mut clauses.invariants,
            &mut clauses.preconditions,
            &mut clauses.postconditions,
        ] {
            group.sort_by(|left, right| left.name.cmp(&right.name));
        }
        Ok(clauses)
    }

    /// FR-101's requires-bound roots (FR-120 "Bounds"): each operation
    /// parameter and result, each field a `modifies` entry grants or a
    /// creatable type declares, and each population the initial states hold.
    /// A type this module cannot enumerate is listed as an unbounded domain.
    pub fn domains(&self) -> Vec<(NodeKey, ValueType)> {
        self.rooted_domains()
            .into_iter()
            .map(|(node, _, value_type)| (node, value_type))
            .collect()
    }

    /// Whether the current native evaluator can enumerate a numeric result
    /// type with its active bounds. Source planning uses this capability
    /// before search rather than treating a missing domain as no outcomes.
    pub fn has_native_result_domain(&self, value_type: &ValueType) -> Result<bool, ExpansionStop> {
        self.value_domain(value_type, &[])
            .map(|domain| domain.is_some())
    }

    /// The finite result constants proved by one operation's checked
    /// postconditions, if an authored top-level conjunct equates `result`
    /// with one typed constant or a finite disjunction of them.
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
    pub fn finite_native_result_values(
        &self,
        package: &CheckedPackage,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
    ) -> Result<Option<Vec<Value>>, ExpansionStop> {
        frames::result_order::with_admission(
            self,
            None,
            |stop| walk::record_scalar_stop(self, None, stop),
            |admission| {
                self.finite_native_result_values_using(
                    package,
                    declaring,
                    operation,
                    result_type,
                    admission,
                )
            },
        )
    }

    fn finite_native_result_values_using(
        &self,
        package: &CheckedPackage,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
        admission: &mut frames::result_order::Admission<'_>,
    ) -> Result<Option<Vec<Value>>, ExpansionStop> {
        if let Some(values) = frames::finite_result_constants(
            self,
            package.checked().operation_clauses(),
            declaring,
            operation,
            result_type,
            admission,
        )? {
            return Ok(Some(values));
        }
        frames::finite_state_result_constants(
            self,
            package.checked().state_clauses(),
            declaring,
            operation,
            result_type,
            admission,
        )
    }

    /// The source locus of the first result-bearing checked postcondition
    /// for one operation, when such a predicate exists.
    #[implements("FSpec-FR-806-AC-9")]
    pub fn native_result_contract_locus(
        &self,
        package: &CheckedPackage,
        declaring: &EffectiveId,
        operation: &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation> {
        let operation_clauses = package
            .checked()
            .operation_clauses()
            .iter()
            .filter(|clause| {
                clause.declaring() == declaring && clause.operation_name() == operation
            });
        frames::result_contract_locus(operation_clauses).or_else(|| {
            let state_clauses = package.checked().state_clauses().iter().filter(|clause| {
                clause.operation().is_some_and(|selected| {
                    selected.declaring() == declaring && selected.declaration().name() == operation
                })
            });
            frames::state_result_contract_locus(state_clauses)
        })
    }

    /// Whether an operation result is completely enumerable either from its
    /// declared type or from the finite checked result fragment.
    ///
    /// # Errors
    /// Retains an original native domain-construction failure before checking
    /// the finite result fragment.
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
    pub fn has_complete_native_result_domain(
        &self,
        package: &CheckedPackage,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
    ) -> Result<bool, ExpansionStop> {
        Ok(self.has_native_result_domain(result_type)?
            || self
                .finite_native_result_values(package, declaring, operation, result_type)?
                .is_some())
    }

    /// Pull only the first member through the ORIGINAL initial generator.
    /// Metadata loans return no Value; native choices use the same constructor
    /// after those loans end. A stopped operation is never native exhaustion.
    #[implements("FR-226-AC-13")]
    pub(crate) fn first_initial_with_constructor(
        &self,
        construct: &walk::DiagnosticValueConstructor<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionStop> {
        self.diagnostic_budget
            .as_ref()
            .ok_or_else(|| walk::stop(BROKEN))?;
        if self.initial_domain {
            initial_domain::first_with_constructor(self, construct)
        } else {
            initial_domain::ranged::first_generated(self, construct)
        }
    }

    /// The active FR-190 bounded domain for one value type. Without a
    /// `max_value_bits` request, this is the ordinary FR-120 finite domain.
    pub(in crate::simulation::model) fn value_domain(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
    ) -> Result<Option<domain::Domain>, ExpansionStop> {
        self.value_domain_with_clock_selectors(value_type, objects, None)
    }

    fn value_domain_with_clock_selectors(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        selectors: Option<&domain::ClockSelectorMaxima>,
    ) -> Result<Option<domain::Domain>, ExpansionStop> {
        let Some(clock_references) = self.clock_references_for(value_type, selectors)? else {
            return Ok(None);
        };
        let bits = match self
            .max_value_bits
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            0 => None,
            bits => Some(bits),
        };
        let references = domain::ReferenceDomains::plain(objects, &clock_references)
            .with_tester_quantities(self.tester_quantities());
        Ok(domain::Domain::of_bounded_with_references(
            value_type,
            &references,
            self.types,
            &self.record_orders,
            bits,
        ))
    }

    fn tester_quantities(&self) -> bool {
        self.tester_quantities
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    pub(super) fn reset_value_bound_cuts(&self) {
        if let Ok(mut cuts) = self.value_bound_cuts.lock() {
            cuts.clear();
        }
    }

    /// Start (or stop, with `false`) capturing the transitions of cut
    /// applications, returning those captured so far.
    pub(super) fn capture_cut_transitions(&self, on: bool) -> Vec<ModelTransition> {
        self.cut_capture
            .lock()
            .map(|mut capture| {
                let taken = capture.take().unwrap_or_default();
                if on {
                    *capture = Some(Vec::new());
                }
                taken
            })
            .unwrap_or_default()
    }

    pub(super) fn record_value_bound_cut(
        &self,
        operation: &str,
        state: &str,
        transition: &ModelTransition,
    ) {
        if let Ok(mut capture) = self.cut_capture.lock() {
            if let Some(captured) = capture.as_mut() {
                captured.push(transition.clone());
            }
        }
        let entry = ModelBasedValueBoundCut {
            operation: operation.to_owned(),
            state: state.to_owned(),
        };
        if let Ok(mut cuts) = self.value_bound_cuts.lock() {
            if !cuts.contains(&entry) {
                cuts.push(entry);
            }
        }
    }

    pub(super) fn value_bound_cuts(&self) -> Vec<ModelBasedValueBoundCut> {
        self.value_bound_cuts
            .lock()
            .map(|cuts| cuts.clone())
            .unwrap_or_default()
    }

    /// Generate inclusive endpoints and adjacent refusal values for every
    /// finite integer field and parameter domain, in declaration order.
    pub fn boundary_partitions(&self) -> Vec<ModelBoundaryPartition> {
        let mut partitions = Vec::new();
        let one = Integer::one();
        let mut roots = self.rooted_domains();
        roots.retain(|(_, path, _)| path.first() != Some(&2));
        roots.sort_by(|(left_node, left_path, _), (right_node, right_path, _)| {
            let rank = |path: &[u32]| match path.first() {
                None => 0_u8,
                Some(0) => 1,
                Some(1) => 2,
                Some(_) => 3,
            };
            rank(left_path)
                .cmp(&rank(right_path))
                .then_with(|| format!("{left_node:?}").cmp(&format!("{right_node:?}")))
                .then_with(|| left_path.cmp(right_path))
        });
        for (node, path, value_type) in roots {
            match &value_type {
                ValueType::Int(domain) => {
                    for (kind, value) in [
                        (ModelBoundaryKind::LowerRefusal, domain.lower().sub(&one)),
                        (ModelBoundaryKind::LowerEndpoint, domain.lower().clone()),
                        (ModelBoundaryKind::UpperEndpoint, domain.upper().clone()),
                        (ModelBoundaryKind::UpperRefusal, domain.upper().add(&one)),
                    ] {
                        partitions.push(ModelBoundaryPartition {
                            node: node.clone(),
                            path: path.clone(),
                            domain: domain.clone(),
                            kind,
                            value,
                            text_value: None,
                            text_profile: None,
                            status: None,
                        });
                    }
                }
                ValueType::Text(text_type) => {
                    let domain = IntegerInterval::new(
                        Integer::from(text_type.min()),
                        Integer::from(text_type.max()),
                    )
                    .expect("a checked text type has ordered bounds");
                    for (kind, length, text) in text_boundary_specs(text_type) {
                        let value = Integer::from(length);
                        partitions.push(ModelBoundaryPartition {
                            node: node.clone(),
                            path: path.clone(),
                            domain: domain.clone(),
                            kind,
                            value,
                            text_value: Some(text),
                            text_profile: Some(text_type.profile()),
                            status: None,
                        });
                    }
                }
                _ => {}
            }
        }
        partitions
    }

    /// [`Self::domains`], each with the child-index path below its node at
    /// which the root sits (FSpec FR-331): empty for a population, `[0, f]`
    /// for a field, `[1, o, p]` for a parameter, `[2, o]` for a result.
    pub fn rooted_domains(&self) -> Vec<(NodeKey, Vec<u32>, ValueType)> {
        self.member_domains(MemberDomainView::Classified)
    }

    /// FR-190 bounded roots, retaining each declared value type rather than
    /// reducing non-enumerable domains to the requires-bound marker type.
    /// Includes operation results, which are computed rather than generated.
    fn generation_domains(&self) -> Vec<(NodeKey, Vec<u32>, ValueType)> {
        self.member_domains(MemberDomainView::Declared)
    }

    #[implements("FSpec-FR-331-AC-50")]
    pub(crate) fn own_field_ordinal(&self, owner: &EffectiveId, name: &str) -> Option<usize> {
        if let Some(ordinal) = self.evaluator().own_field_ordinal(owner, name) {
            return Some(ordinal);
        }
        let mut names = self
            .types
            .attributes(owner.clone())
            .into_iter()
            .flatten()
            .filter(|attribute| attribute.owner() == *owner)
            .map(|attribute| attribute.field().name().to_owned())
            .collect::<Vec<_>>();
        for timed in self.input.timed_models {
            for clock in timed.clocks().iter().filter(|clock| clock.owner() == owner) {
                if let Some(filament_checked::model::timed::ClockPlaceStep::Field(name)) =
                    clock.path().first()
                {
                    names.push(name.clone());
                }
            }
        }
        names.sort_unstable();
        names.dedup();
        names
            .binary_search_by(|candidate| candidate.as_str().cmp(name))
            .ok()
    }

    #[implements("FR-281-AC-22", "FR-120-AC-38")]
    #[implements("FSpec-FR-331-AC-50")]
    fn member_domains(&self, view: MemberDomainView) -> Vec<(NodeKey, Vec<u32>, ValueType)> {
        let declared = matches!(view, MemberDomainView::Declared);
        let classified = matches!(view, MemberDomainView::Classified);
        let tester_quantities = classified && self.tester_quantities();
        let finite = if tester_quantities {
            domain::finite_tester_domain
        } else {
            domain::finite
        };
        let mut roots = Vec::new();
        let mut root = |node: Option<NodeKey>, base: Vec<u32>, value_type: &ValueType| {
            let Some(node) = node else {
                return;
            };
            if declared {
                roots.push((node, base, value_type.clone()));
                return;
            }
            let value_type = match value_type {
                ValueType::Integer => self
                    .proof_integer_ranges
                    .get(&DomainKey::Node {
                        node: node.clone(),
                        path: base.clone(),
                    })
                    .map(|range| ValueType::Int(range.clone()))
                    .unwrap_or_else(|| value_type.clone()),
                _ => value_type.clone(),
            };
            if !classified {
                roots.push((node, base, value_type));
                return;
            }
            let value_type = if tester_quantities
                && matches!(
                    value_type,
                    ValueType::BoundedQuantity(_) | ValueType::CarriedQuantity(_)
                ) {
                value_type
            } else {
                root_classification_type(&value_type)
            };
            let size_bits = self
                .max_value_bits
                .load(std::sync::atomic::Ordering::Relaxed);
            let bounded = if matches!(&value_type, ValueType::Population(_))
                || domain::enumerable(&value_type)
            {
                value_type
            } else if finite(&value_type, self.types) {
                // A finite enum, record or tuple (STD-508), its extent
                // read whole.
                ValueType::Boolean
            } else if matches!(&value_type, ValueType::Integer) && size_bits > 0 {
                let extent = Integer::one()
                    .shifted_left(u64::from(size_bits))
                    .sub(&Integer::one());
                let interval = filament_exact::IntegerInterval::new(
                    extent.mul(&Integer::from(-1_i64)),
                    extent,
                );
                match interval {
                    Ok(interval) => ValueType::Int(interval),
                    Err(_) => ValueType::Integer,
                }
            } else {
                value_type
            };
            roots.push((node, base, bounded));
        };
        // FSpec FR-331 "Model member domain keys": a member's domain is the
        // model declaration node of its declaring type and the member's path
        // (field `[0, f]`, parameter `[1, o, p]`, result `[2, o]`), `f` and
        // `o` the ordinal among the type's own fields and operations in
        // UTF-8 name order and `p` the declared parameter position.
        let type_node = |id: &EffectiveId| {
            let original = id.original();
            fsl_semantics::model::key::model_node_key(
                original.package(),
                "model",
                "object_type",
                original.node(),
            )
            .ok()
        };
        for declaration in self.types.object_types() {
            let owner = declaration.key();
            if self.model.type_key(owner.clone()).is_none() {
                continue;
            }
            let declared = self.operations.declared_by(owner.clone());
            let mut names: Vec<&str> = declared.iter().map(|operation| operation.name()).collect();
            names.sort_unstable();
            for operation in declared {
                let Some(ordinal) = names
                    .binary_search(&operation.name())
                    .ok()
                    .and_then(|ordinal| u32::try_from(ordinal).ok())
                else {
                    continue;
                };
                let clocks: BTreeSet<usize> = operation
                    .clock_parameters()
                    .iter()
                    .map(|(position, _)| *position)
                    .collect();
                let mut declared_positions =
                    (0_usize..).filter(|position| !clocks.contains(position));
                for (position, (_, value_type)) in operation.parameters().iter().enumerate() {
                    let declared_position = declared_positions.next().unwrap_or(position);
                    // A random parameter's finite domain is its support
                    // (ADR-024 PM-1), whatever its declared type.
                    if !domain::enumerable(value_type)
                        && self
                            .probabilistic
                            .support(declaration.key(), operation.name(), position)
                            .is_some()
                    {
                        continue;
                    }
                    let Ok(declared_position) = u32::try_from(declared_position) else {
                        continue;
                    };
                    root(
                        type_node(&owner),
                        vec![1, ordinal, declared_position],
                        value_type,
                    );
                }
                if let Some(result) = operation.result() {
                    root(type_node(&owner), vec![2, ordinal], result);
                }
            }
        }
        let granted = self.granted();
        let field_types: BTreeMap<&DeclarationKey, ValueType> = self
            .fields
            .values()
            .flat_map(|fields| fields.iter())
            .map(|field| {
                let declared = field.value_type.clone();
                (
                    &field.key,
                    if field.optional {
                        ValueType::option(declared)
                    } else {
                        declared
                    },
                )
            })
            .collect();
        // Each field's declaring type and ordinal among that type's own
        // fields, found through the effective attribute set of every type
        // (which lists a field in the same order as `self.fields`).
        let mut field_homes: BTreeMap<&DeclarationKey, (EffectiveId, u32)> = BTreeMap::new();
        for declaration in self.types.object_types() {
            let Some(type_key) = self.model.type_key(declaration.key()) else {
                continue;
            };
            let (Some(fields), Some(attributes)) = (
                self.fields.get(type_key),
                self.types.attributes(declaration.key()),
            ) else {
                continue;
            };
            let attributes: Vec<_> = attributes.into_iter().collect();
            for field in fields.iter() {
                // A field is found by name in the effective set: an eval-side
                // member (a clock count or presence bit) is named for the
                // clock field it stands for.
                let Some(attribute) = attributes
                    .iter()
                    .find(|attribute| attribute.field().name() == field.name)
                else {
                    continue;
                };
                let owner = attribute.owner();
                let Some(ordinal) = self
                    .own_field_ordinal(&owner, attribute.field().name())
                    .and_then(|ordinal| u32::try_from(ordinal).ok())
                else {
                    continue;
                };
                field_homes.insert(&field.key, (owner, ordinal));
            }
        }
        // An eval-side clock member stands for a clock field its owner
        // declares in a `time` declaration, outside the owner's data
        // attributes: it is keyed under that owner by its place in the
        // owner's one name-ordered sequence of own fields.
        let mut clock_fields: BTreeMap<EffectiveId, BTreeMap<String, &DeclarationKey>> =
            BTreeMap::new();
        for timed in self.input.timed_models {
            for clock in timed.clocks() {
                let Some(filament_checked::model::timed::ClockPlaceStep::Field(name)) =
                    clock.path().first()
                else {
                    continue;
                };
                if field_homes.contains_key(clock.field()) {
                    continue;
                }
                clock_fields
                    .entry(clock.owner().clone())
                    .or_default()
                    .insert(name.clone(), clock.field());
            }
        }
        for (owner, named) in &clock_fields {
            for (name, key) in named {
                if let Some(ordinal) = self
                    .own_field_ordinal(owner, name)
                    .and_then(|ordinal| u32::try_from(ordinal).ok())
                {
                    field_homes.insert(key, (owner.clone(), ordinal));
                }
            }
        }
        // A pure-clock collection's count is a root only where a frame
        // grants it: with no declared maximum it is then unbounded. An
        // ungranted one ranges its initial count up to `max_clocks` (FR-230
        // "Initial element count").
        let root_fields: Vec<_> = if declared || self.initial_domain {
            field_types.keys().copied().collect()
        } else {
            granted.iter().collect()
        };
        for key in root_fields {
            // FR-190 classes E/C keep clock-bearing roots under FR-230;
            // their eval-side count/presence encoding is not a size-bound
            // mathematical Integer generation domain.
            if !classified
                && self
                    .input
                    .timed_models
                    .iter()
                    .any(|timed| timed.clocks().iter().any(|clock| clock.field() == key))
            {
                continue;
            }
            if let (Some(value_type), Some((owner, ordinal))) =
                (field_types.get(key), field_homes.get(key))
            {
                if granted.contains(key) && clock_size::selected_map(&self.clock_size_places, key) {
                    // FR-230 classifies a frame-granted clock map as an
                    // unbounded collection domain. No finite ordinal count
                    // can substitute for its unavailable clock values.
                    let unbounded = ValueType::collection(filament_exact::CollectionType::new(
                        filament_exact::CollectionKind::Sequence,
                        ValueType::Boolean,
                        None,
                    ));
                    root(type_node(owner), vec![0, *ordinal], &unbounded);
                } else {
                    root(type_node(owner), vec![0, *ordinal], value_type);
                }
            }
        }
        let held: BTreeSet<&DeclarationKey> = self
            .initial_base
            .iter()
            .flat_map(|state| state.state().populations.keys())
            .collect();
        for population in held {
            let bound = self
                .universes
                .get(population)
                .map(|keys| u64::try_from(keys.len()).unwrap_or(u64::MAX));
            root(
                fsl_semantics::model::key::population_node_key(population).ok(),
                Vec::new(),
                &ValueType::Population(bound),
            );
        }
        roots
    }

    /// FR-125 Instancing: the instances of an `over (x: T)` parameter of
    /// type `over` under this subject's universes, in the canonical order.
    ///
    /// A population admits `T` when one of its member types is `T`, a
    /// subtype or a supertype of `T`. Each key held by at least one initial
    /// state is one instance. A key held in multiple admitting populations
    /// is listed at its first occurrence in canonical population and key order.
    /// A type no population admits, and a type that is not an object
    /// reference, has no instance.
    ///
    /// # Errors
    ///
    /// [`NotSimulated::RequiresBound`] naming every admitting population
    /// with no universe, before any instance is listed (FR-120 "Bounds");
    /// [`NotSimulated::Extent`] when that classification stops or a
    /// population's identity text does not encode.
    #[implements("FR-125-AC-19", "FR-125-AC-20")]
    pub fn instances(&self, over: &ValueType) -> Result<Vec<ModelInstance>, NotSimulated> {
        let ValueType::Reference(parameter) = over else {
            return Ok(Vec::new());
        };
        footprints::universe::instances_legacy(self, parameter)
    }

    /// Original reference-only instance query under the SAME constructor's
    /// metadata loan. Native/static failures remain the complete original enum;
    /// the caller checks its real constructor first stop before unwind.
    #[implements("FR-125-AC-19", "FR-125-AC-20", "FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn reference_instances_with_constructor(
        &self,
        parameter: &EffectiveId,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Result<Vec<ModelInstance>, UniverseError>, ExpansionStop> {
        walk::prepare_diagnostic_metadata(self, construct, &mut |values| {
            Ok(footprints::universe::instances_with_values(
                self, parameter, values, identity,
            ))
        })
    }

    /// FR-125 "Instancing", the one admission and de-duplication rule of
    /// [`Self::instances`] and [`Self::instances_with_meter`]. The caller
    /// offers each universe key in canonical population and key order; the
    /// key is an instance when some initial state holds it in `population`
    /// and it was not already selected from an earlier one.
    #[implements("FR-125-AC-10")]
    #[implements("FR-226-AC-13")]
    fn selects_instance<'k, S: SelectedKeys<'k>>(
        &self,
        population: &DeclarationKey,
        key: &'k str,
        selected: &mut S,
    ) -> Result<bool, S::Stop> {
        // Generated stages change field values only. The base states
        // supply every initial object's type identity and population.
        let mut states = selected.states(&self.initial_base)?;
        while let Some(state) = selected.next_state(&mut states)? {
            if selected.contains(state.state(), population, key)? {
                return selected.select(key);
            }
        }
        Ok(false)
    }

    /// Return the non-empty admitted instances for a claim's `over` type.
    ///
    /// FR-125-AC-13's order is extent/bound, no initial state, conflicting
    /// identity, and no instance. Identity checks are deferred here so the
    /// claim can report the earlier outcomes first.
    #[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-23")]
    pub fn claim_instances(&self, over: &ValueType) -> Result<ClaimInstances, NoClaimInstances> {
        let instances = self
            .instances(over)
            .map_err(NoClaimInstances::NotSimulated)?;
        if self.initial_base.is_empty() {
            return Err(NoClaimInstances::NoInitialState);
        }
        if instances.is_empty() {
            return Err(NoClaimInstances::NoInstance);
        }
        Ok(ClaimInstances(instances))
    }

    /// The `over` instances of a claim, from [`Self::claim_instances`], for a
    /// caller that settles the two instancing outcomes itself: a subject with
    /// no initial state or no instance is the typed [`ClaimBindings::Empty`],
    /// never an empty list.
    ///
    /// # Errors
    ///
    /// The [`NotSimulated`] of [`Self::claim_instances`].
    #[implements("FR-125-AC-13")]
    pub fn claim_bindings(&self, over: &ValueType) -> Result<ClaimBindings, NotSimulated> {
        match self.claim_instances(over) {
            Ok(instances) => Ok(ClaimBindings::Instances(instances)),
            Err(NoClaimInstances::NotSimulated(error)) => Err(error),
            Err(NoClaimInstances::NoInitialState) => {
                Ok(ClaimBindings::Empty(EmptyClaim::NoInitialState))
            }
            Err(NoClaimInstances::NoInstance) => Ok(ClaimBindings::Empty(EmptyClaim::NoInstance)),
        }
    }

    /// The first of FR-125's outcomes a parameter of object type `object`
    /// raises before any initial state is read: `RequiresBound` when an
    /// overlapping population has no universe.
    ///
    /// # Errors
    ///
    /// [`NotSimulated`] naming that outcome.
    pub fn check_parameter_bound(&self, object: &EffectiveId) -> Result<(), NotSimulated> {
        self.universe_members(object).map(|_| ())
    }

    /// Whether some initial state of the subject exists.
    #[must_use]
    pub fn has_initial_state(&self) -> bool {
        !self.initial_base.is_empty()
    }

    /// The conflicting identity two initial member records make, among the
    /// populations that overlap the object type `parameter`.
    #[must_use]
    pub fn identity_conflict(
        &self,
        parameter: &EffectiveId,
    ) -> Option<crate::simulation::ConflictingIdentity> {
        if self.split_identities.is_empty() {
            return None;
        }
        let overlapping: BTreeSet<&DeclarationKey> = self
            .populations
            .iter()
            .filter(|population| self.overlaps(population, parameter.clone()))
            .map(|population| &population.key)
            .collect();
        self.conflict_among(&|population| overlapping.contains(population))
    }

    /// The one `conflicting-identity` rule: the first key whose records in the
    /// populations `among` selects have two types.
    #[implements("FR-125-AC-13", "FR-125-AC-23", "FR-1012-AC-14")]
    fn conflict_among(
        &self,
        among: &dyn Fn(&DeclarationKey) -> bool,
    ) -> Option<crate::simulation::ConflictingIdentity> {
        self.split_identities
            .iter()
            .find_map(|((_, key), records)| {
                let mut types = records
                    .iter()
                    .filter(|(population, _)| among(population))
                    .map(|(_, object_type)| object_type);
                let first = types.next()?;
                let second = types.find(|other| *other != first)?;
                Some(crate::simulation::ConflictingIdentity {
                    key: key.clone(),
                    first_type: first.node.clone(),
                    second_type: second.node.clone(),
                })
            })
    }

    /// Every key a hyper parameter of object type `object` may name in an
    /// identity or an encoding (FR-315 `instance-binding`): each of its
    /// [`Self::instances`]; for a subject whose initial list is empty,
    /// every key of the universes of the overlapping populations, since the
    /// item then settles `NoInitialState`.
    ///
    /// # Errors
    ///
    /// As [`Self::instances`].
    #[implements("FR-315-AC-59")]
    pub fn hyper_bindable(&self, object: &EffectiveId) -> Result<Vec<ModelInstance>, NotSimulated> {
        if !self.initial_base.is_empty() {
            return self.instances(&ValueType::Reference(object.clone()));
        }
        let mut seen = BTreeSet::new();
        Ok(self
            .universe_members(object)?
            .filter(|(_, key)| seen.insert(*key))
            .map(|(population, key)| ModelInstance {
                population: population.clone(),
                key: key.to_owned(),
            })
            .collect())
    }

    /// [`Self::universe_members_where`] the populations that overlap the
    /// object type `parameter`.
    fn universe_members<'s>(
        &'s self,
        parameter: &EffectiveId,
    ) -> Result<impl Iterator<Item = (&'s DeclarationKey, &'s str)> + 's, NotSimulated> {
        self.universe_members_where(&|population| self.overlaps(population, parameter.clone()))
    }

    /// Every declared key in each population `admits` selects, including keys
    /// no initial state holds. Populations follow declaration identity text
    /// order and their keys keep the order of each universe list.
    fn universe_members_where<'s>(
        &'s self,
        admits: &dyn Fn(&fsl_semantics::model::state::StatePopulation) -> bool,
    ) -> Result<impl Iterator<Item = (&'s DeclarationKey, &'s str)> + 's, NotSimulated> {
        let admitting = footprints::universe::admitting(
            self,
            &mut |population| Ok(admits(population)),
            &footprints::universe::Legacy,
        )?;
        Ok(admitting.into_iter().flat_map(move |(_, population)| {
            self.universes
                .get(population)
                .into_iter()
                .flatten()
                .map(move |key| (population, key.as_str()))
        }))
    }

    /// The universe keys that do not have an admitted initial member for an
    /// `over` parameter, in canonical population and key order. Keys listed by
    /// more than one overlapping population occur once. An object created only
    /// by a reachable operation remains excluded because instancing is based
    /// on initial states.
    ///
    /// # Errors
    /// Returns the same bound and identity classification errors as
    /// [`Self::instances`].
    pub fn excluded_keys(&self, over: &ValueType) -> Result<Vec<String>, NotSimulated> {
        let ValueType::Reference(parameter) = over else {
            return Ok(Vec::new());
        };
        footprints::universe::excluded_legacy(self, parameter)
    }

    /// List policy instances in the existing deterministic order, charging
    /// caller-owned traversal, ordering and full new capacities before growth.
    /// The ordinary unmetered instance API remains unchanged.
    ///
    /// # Errors
    /// The original instance admission, scalar accounting, cancellation or
    /// allocation/encoding refusal; no partial instance list is returned.
    #[implements("FR-125-AC-8", "FR-125-AC-10")]
    #[implements("FR-255-AC-69")]
    pub fn instances_with_meter(
        &self,
        over: &ValueType,
        meter: &mut Meter,
    ) -> Result<Vec<ModelInstance>, crate::automaton::PolicyStateError> {
        use crate::automaton::PolicyStateError;
        use fsl_eval_kernel::policy_budget::{declaration_bytes, Budget};
        let budget = Budget::new(meter);
        budget.work(0)?;
        let ValueType::Reference(parameter) = over else {
            return Ok(Vec::new());
        };
        let mut admitting = Vec::new();
        for population in &self.populations {
            budget.work(1)?;
            if self.overlaps_with_budget(population, parameter, &budget)? {
                let identity = declaration_bytes(&population.key, &budget)?;
                budget.growth(&mut admitting, 1)?;
                admitting.push((identity, &population.key));
            }
        }
        let mut unbounded = Vec::new();
        for (_, population) in &admitting {
            budget.work(1)?;
            if self.universe_with_budget(population, &budget)?.is_none() {
                budget.growth(&mut unbounded, 1)?;
                unbounded.push(*population);
            }
        }
        let extent = fsl_semantics::family::classify_unbounded_populations_with(
            &unbounded,
            &mut |units| {
                budget.work(usize::try_from(units).map_err(|_| PolicyStateError::Invalid)?)
            },
            &mut |bytes| budget.reserve(bytes),
        )
        .map_err(|error| match error {
            filament_exact::NodeKeyConstructionError::Policy(error) => error,
            filament_exact::NodeKeyConstructionError::Construction(
                filament_exact::InvalidNodeKey::Allocation { requested },
            ) => PolicyStateError::Encoding(filament_canonical::Error::Allocation { requested }),
            filament_exact::NodeKeyConstructionError::Construction(_) => PolicyStateError::Invalid,
        })?;
        if let fsl_semantics::family::ClaimExtent::Unbounded(domains) = extent {
            return Err(crate::simulation::NotSimulated::RequiresBound(
                crate::simulation::RequiresBound {
                    domains: Some(domains),
                    capacities: Vec::new(),
                    clock_references: Vec::new(),
                },
            )
            .into());
        }
        for records in self.split_identities.values() {
            budget.work(records.len())?;
        }
        let conflict =
            self.conflict_among(&|population| admitting.iter().any(|(_, key)| *key == population));
        if let Some(conflict) = conflict {
            return Err(NotSimulated::ConflictingIdentity(Box::new(conflict)).into());
        }
        // Insertion sort keeps the byte-comparison schedule caller-controlled:
        // every inspected pair is admitted before comparison and movement.
        for position in 1..admitting.len() {
            let mut at = position;
            while at > 0 {
                let (left, right) = (&admitting[at - 1].0, &admitting[at].0);
                let mut order = std::cmp::Ordering::Equal;
                for (left, right) in left.iter().zip(right) {
                    budget.work(1)?;
                    order = left.cmp(right);
                    if order != std::cmp::Ordering::Equal {
                        break;
                    }
                }
                if order == std::cmp::Ordering::Equal {
                    budget.work(1)?;
                    order = left.len().cmp(&right.len());
                }
                if order != std::cmp::Ordering::Greater {
                    break;
                }
                budget.work(1)?;
                admitting.swap(at - 1, at);
                at -= 1;
            }
        }
        let mut instances = Vec::new();
        let mut selected = MeteredKeys {
            budget: &budget,
            keys: Vec::new(),
        };
        for (_, population) in admitting {
            budget.work(1)?;
            for key in self
                .universe_with_budget(population, &budget)?
                .into_iter()
                .flatten()
            {
                budget.work(1)?;
                if !self.selects_instance(population, key, &mut selected)? {
                    continue;
                }
                let population = DeclarationKey {
                    package: budget.text(&population.package)?,
                    node: budget.text(&population.node)?,
                };
                let key = budget.text(key)?;
                budget.growth(&mut instances, 1)?;
                instances.push(ModelInstance { population, key });
            }
        }
        Ok(instances)
    }

    fn universe_with_budget(
        &self,
        population: &DeclarationKey,
        budget: &fsl_eval_kernel::policy_budget::Budget<'_, crate::automaton::PolicyStateError>,
    ) -> Result<Option<&Vec<String>>, crate::automaton::PolicyStateError> {
        for (candidate, keys) in &self.universes {
            budget.work(1)?;
            if budget.compare_declarations(candidate, population)? == std::cmp::Ordering::Equal {
                return Ok(Some(keys));
            }
        }
        Ok(None)
    }

    #[implements("FR-255-AC-69")]
    fn overlaps_with_budget(
        &self,
        population: &fsl_semantics::model::state::StatePopulation,
        parameter: &EffectiveId,
        budget: &fsl_eval_kernel::policy_budget::Budget<'_, crate::automaton::PolicyStateError>,
    ) -> Result<bool, crate::automaton::PolicyStateError> {
        for member in &population.member_types {
            budget.work(1)?;
            let Some(member) = self.model.type_identity_with_work(member, &mut |units| {
                budget.work(
                    usize::try_from(units)
                        .map_err(|_| crate::automaton::PolicyStateError::Invalid)?,
                )
            })?
            else {
                continue;
            };
            // The admitted conformance API owns both arguments. Their real
            // copies use its identity reservation hook; its internal query
            // work still needs the owner's borrowed metered seam.
            if self
                .types
                .conforms(budget.effective(member)?, budget.effective(parameter)?)
                || self
                    .types
                    .conforms(budget.effective(parameter)?, budget.effective(member)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `population` overlaps the object type `parameter` (FR-125
    /// Instancing): one of its member types conforms to `parameter` or
    /// `parameter` conforms to one of them.
    pub fn overlaps(
        &self,
        population: &fsl_semantics::model::state::StatePopulation,
        parameter: EffectiveId,
    ) -> bool {
        population.member_types.iter().any(|member| {
            self.model.type_identity(member).is_some_and(|member| {
                self.types.conforms(member.clone(), parameter.clone())
                    || self.types.conforms(parameter.clone(), member)
            })
        })
    }

    /// The typed value an FR-338 key context binds for `instance` of a
    /// parameter of object type `over`: the reference to its key in the
    /// universe of `over`'s declared type. It is a function of the instance
    /// and the parameter alone, never of a state's object.
    ///
    /// # Errors
    ///
    /// An [`InternalFault`] when no selected model declares `over`, or the
    /// key, which [`ModelSystem::new`] admitted, has no reference.
    #[implements("FR-125-AC-9")]
    pub fn bound_reference(
        &self,
        over: EffectiveId,
        instance: &ModelInstance,
    ) -> Result<ObjectReference, InternalFault> {
        match self.bound_reference_using(over, instance, &footprints::universe::Legacy) {
            Ok(original) => original,
            Err(never) => match never {},
        }
    }

    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn bound_reference_using<Input, P: footprints::universe::ReferenceProvision<Input>>(
        &self,
        over: Input,
        instance: &ModelInstance,
        provision: &P,
    ) -> Result<Result<ObjectReference, InternalFault>, P::Error> {
        let Some(type_key) = provision.type_key(self, over)? else {
            return Ok(Err(InternalFault::new(
                "model-simulation",
                "over-type-declared",
            )));
        };
        Ok(provision
            .reference(self, type_key, &instance.key)?
            .ok_or_else(|| InternalFault::new("model-simulation", "universe-key-references")))
    }

    /// The reference a binding of `instance`, for a parameter of object type
    /// `declared`, is written as (FR-125 "Instancing"): the universe of
    /// `declared`, the type of the member record an initial state admits for
    /// the key in that universe, and the key. Only a subject whose initial
    /// list is empty, which admits no key, writes `declared`.
    ///
    /// # Errors
    ///
    /// As [`Self::bound_reference`]; a fault for a key no initial state of a
    /// non-empty initial list admits.
    #[implements("FR-125-AC-9", "FR-125-AC-19")]
    pub fn written_reference(
        &self,
        declared: EffectiveId,
        instance: &ModelInstance,
    ) -> Result<ObjectReference, InternalFault> {
        match self.written_reference_using(declared, instance, &footprints::universe::Legacy) {
            Ok(original) => original,
            Err(never) => match never {},
        }
    }

    #[implements("FR-125-AC-9", "FR-125-AC-19", "FR-226-AC-13")]
    fn written_reference_using<Input, P: footprints::universe::ReferenceProvision<Input>>(
        &self,
        declared: Input,
        instance: &ModelInstance,
        provision: &P,
    ) -> Result<Result<ObjectReference, InternalFault>, P::Error> {
        let declared = match self.bound_reference_using(declared, instance, provision)? {
            Ok(declared) => declared,
            Err(original) => return Ok(Err(original)),
        };
        // Legacy retains its original owned query and native logarithmic get.
        // Paid borrows the exact universe/key and funds its actual iterator.
        let query = provision.query(&declared, instance)?;
        let mut held = None;
        if let Some(records) = provision.lookup(&self.split_identities, &query)? {
            provision.visit()?;
            let mut records = records.iter();
            loop {
                provision.visit()?;
                let Some((population, object_type)) = records.next() else {
                    break;
                };
                if provision.population_equal(population, &instance.population)? {
                    held = Some(object_type);
                    break;
                }
            }
        }
        let admitted = match held {
            Some(original) => Some(original),
            None => provision.lookup(&self.admitted_types, &query)?,
        };
        let Some(admitted) = admitted else {
            if self.initial_base.is_empty() {
                drop(query);
                return Ok(Ok(declared));
            }
            return Ok(Err(InternalFault::new(
                "model-simulation",
                "bound-key-admitted",
            )));
        };
        let reference = provision.reference(self, admitted, &instance.key)?;
        let result = reference
            .ok_or_else(|| InternalFault::new("model-simulation", "admitted-key-references"));
        // Keep Legacy's owned temporary alive through the original second
        // construction/error classification. Paid's query owns no native identity.
        drop(query);
        Ok(result)
    }

    /// Produce the original declared reference through the SAME actual
    /// controlled value constructor; the native semantic failure stays separate.
    #[implements("FR-125-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    #[cfg(test)]
    pub(crate) fn bound_reference_with_constructor(
        &self,
        over: &EffectiveId,
        instance: &ModelInstance,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionStop> {
        self.reference_with_constructor(construct, &mut |values| {
            self.bound_reference_using(over, instance, &std::cell::RefCell::new(values))
        })
    }

    /// Same written-reference selection and original index authority, under
    /// the mandatory actual constructor. No observation/member inference.
    #[implements("FR-125-AC-9", "FR-125-AC-19", "FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn written_reference_with_constructor(
        &self,
        declared: &EffectiveId,
        instance: &ModelInstance,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionStop> {
        self.reference_with_constructor(construct, &mut |values| {
            self.written_reference_using(declared, instance, &std::cell::RefCell::new(values))
        })
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn reference_with_constructor(
        &self,
        construct: &DiagnosticValueConstructor<'_>,
        build: &mut impl FnMut(
            &mut domain::values::Values<'_>,
        )
            -> Result<Result<ObjectReference, InternalFault>, ModelKeyExpansionError>,
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionStop> {
        let accounting = self
            .diagnostic_budget
            .as_ref()
            .ok_or_else(|| walk::stop(BROKEN))?;
        let record = |cause| {
            let mut first = accounting.stopped.lock().expect("diagnostic stop lock");
            if first.is_none() {
                *first = Some(cause);
            }
        };
        let mut native = None;
        let constructed = construct(&mut |meter, _session, budget| {
            let mut values = domain::values::Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            let result = build(&mut values);
            if let Some(original) = values.stopped.take() {
                return Err(original);
            }
            let reference = match result? {
                Ok(reference) => reference,
                Err(original) => {
                    native = Some(original);
                    return Ok(None);
                }
            };
            let header = values.payload();
            values.required(header)?;
            Ok(Some(Value::Reference(reference)))
        })?;
        if let Some(original) = native {
            return Ok(Err(original));
        }
        match constructed {
            Some(Value::Reference(reference)) => Ok(Ok(reference)),
            Some(_) | None => Err(walk::stop(BROKEN)),
        }
    }

    /// ADR-027 FT-3: every object of this subject's universe whose type
    /// declares `field`, in canonical order, computed once per field.
    ///
    /// `None` when no object type declares it or a population has no
    /// universe to list, including a reference that does not resolve. That
    /// is intentional: the caller then keeps the field on any object, the
    /// wider footprint, so a fault here costs precision and never a
    /// dependence.
    pub(crate) fn universe_declaring(
        &self,
        field: &DeclarationKey,
    ) -> Option<Vec<ObjectReference>> {
        let mut cache = self
            .declaring
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        cache
            .entry(field.clone())
            .or_insert_with(|| self.compute_universe_declaring(field))
            .clone()
    }

    #[implements("FR-155-AC-2")]
    fn compute_universe_declaring(&self, field: &DeclarationKey) -> Option<Vec<ObjectReference>> {
        let mut objects = Vec::new();
        for (type_key, fields) in &self.fields {
            if !fields.iter().any(|declared| &declared.key == field) {
                continue;
            }
            let identity = self.model.type_identity(type_key)?;
            let over = ValueType::Reference(identity.clone());
            for instance in self.instances(&over).ok()? {
                objects.push(self.bound_reference(identity.clone(), &instance).ok()?);
            }
            for key in self.excluded_keys(&over).ok()? {
                objects.push(self.model.object_reference(type_key, &key).ok()?);
            }
        }
        objects.sort();
        objects.dedup();
        (!objects.is_empty()).then_some(objects)
    }

    /// The non-abstract object types `effect` creates (FR-013): each conforms
    /// to a `creates` entry.
    fn creatable_types(&self, effect: &OperationEffect) -> Vec<DeclarationKey> {
        let mut creatable = Vec::new();
        for declaration in self.types.object_types() {
            let Some(key) = self.model.type_key(declaration.key()) else {
                continue;
            };
            if self.model.is_abstract(key) {
                continue;
            }
            let conforms = effect.creates.iter().any(|grant| {
                self.model
                    .type_identity(grant)
                    .is_some_and(|target| self.types.conforms(declaration.key(), target))
            });
            if conforms {
                creatable.push(key.clone());
            }
        }
        creatable.sort();
        creatable
    }
}

#[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
#[implements("FR-921-AC-29", "FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-87")]
fn worker_selection_inputs<'a>(
    selections: fsl_semantics::model::observation::ModelSelections<'a>,
    other_models: Option<&StateModel>,
) -> (
    Vec<filament_checked::model::domain_package::DomainPackageRef>,
    Option<Vec<fsl_semantics::model::state::StatePopulation>>,
) {
    (
        selections.selections().to_vec(),
        other_models.map(|model| model.populations().to_vec()),
    )
}

#[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
#[implements("FR-921-AC-29", "FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-87")]
fn required_normalized_models<'a>(
    input: &'a ModelCheckInput<'_>,
) -> Result<&'a std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>, AdmissionFailure>
{
    input
        .normalized_models()
        .ok_or_else(|| fault("missing-prepared-model-owners"))
}

fn text_nul_value(length: u64) -> String {
    let count = usize::try_from(length).expect("text boundary length fits this platform");
    let mut value = String::new();
    value
        .try_reserve_exact(count)
        .expect("text boundary length can be allocated");
    value.extend(std::iter::repeat_n('\0', count));
    value
}

fn text_boundary_specs(
    text_type: &filament_exact::TextType,
) -> Vec<(ModelBoundaryKind, u64, String)> {
    let min = text_type.min();
    let max = text_type.max();
    let mut boundaries = Vec::new();
    if min == 0 {
        boundaries.push((ModelBoundaryKind::Empty, 0));
    } else {
        boundaries.push((ModelBoundaryKind::LowerEndpoint, min));
    }
    if min <= 1 && 1 <= max {
        boundaries.push((ModelBoundaryKind::Singleton, 1));
    }
    boundaries.push((ModelBoundaryKind::UpperEndpoint, max));
    if min > 0 {
        boundaries.push((ModelBoundaryKind::LowerRefusal, min - 1));
    }
    if let Some(outside) = max.checked_add(1) {
        boundaries.push((ModelBoundaryKind::UpperRefusal, outside));
    }
    boundaries
        .into_iter()
        .map(|(kind, length)| (kind, length, text_nul_value(length)))
        .chain(text_normalization_specs(text_type))
        .collect()
}

fn text_normalization_specs(
    text_type: &filament_exact::TextType,
) -> Vec<(ModelBoundaryKind, u64, String)> {
    const WITNESSES: [&str; 8] = [
        "\u{00e9}",
        "e\u{0301}",
        "d\u{0307}\u{0323}",
        "d\u{0323}\u{0307}",
        "\u{ac00}",
        "\u{1100}\u{1161}",
        "\u{212b}",
        "\u{fb01}",
    ];
    let profile = text_type.profile();
    let mut seen = std::collections::BTreeSet::new();
    WITNESSES
        .into_iter()
        .filter_map(|spelling| {
            let retained = profile
                .normalization()
                .map(|form| form.apply(spelling).collect::<String>())
                .unwrap_or_else(|| spelling.to_owned());
            let length = profile.length(&retained);
            if !(text_type.min()..=text_type.max()).contains(&length)
                || !seen.insert(retained.clone())
            {
                return None;
            }
            Some((ModelBoundaryKind::Normalization, length, retained))
        })
        .collect()
}

/// The classify_extent input for a rooted quantity: quantity domains are
/// integral before the classifier decides whether the root is bounded.
pub(crate) fn root_classification_type(value_type: &ValueType) -> ValueType {
    match value_type {
        ValueType::Quantity(_) | ValueType::BoundedQuantity(_) | ValueType::CarriedQuantity(_) => {
            ValueType::Integer
        }
        other => other.clone(),
    }
}

impl TransitionSystem for ModelSystem<'_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionStop;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.generated_initial()
    }

    #[implements("FR-120-AC-4")]
    fn key(&self, state: &Self::State) -> Self::Key {
        let key = encode::model_key(&self.model, state.state(), self.typing());
        #[cfg(feature = "engine-probe")]
        let key = encode::ModelKey(key.0, self.input.work_observer.clone());
        key
    }

    #[implements("FR-101-AC-21")]
    fn packed_state(&self, state: &Self::State) -> Option<crate::simulation::PackedPayload> {
        if let Some(snapshot) = self
            .packed_layout()
            .and_then(|layout| PackedModelSnapshot::pack(layout, state))
        {
            return Some(crate::simulation::PackedPayload::new(snapshot));
        }
        let (key, _) = self.state_key(state, identity_limits()).ok()?;
        Some(crate::simulation::PackedPayload::new(
            CanonicalModelSnapshot::new(key, state.provenance().clone()),
        ))
    }

    #[implements("FR-101-AC-21")]
    fn restore_packed_state(
        &self,
        payload: &crate::simulation::PackedPayload,
    ) -> Option<Result<Self::State, ExpansionStop>> {
        if let Some(snapshot) = payload.downcast_ref::<PackedModelSnapshot>() {
            return Some(snapshot.unpack().ok_or_else(|| walk::stop(BROKEN)));
        }
        let snapshot = payload.downcast_ref::<CanonicalModelSnapshot>()?;
        Some(
            self.restore_state_key_for_reconstruction(snapshot.key(), identity_limits())
                .map(|state| state.with_provenance(snapshot.provenance().clone()))
                .map_err(|_| walk::stop(BROKEN)),
        )
    }

    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.canonical_state_key_ref_with_identity(state, identity)
            .cloned()
    }

    #[implements("FR-101-AC-1")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn encoded_transition_key(
        &self,
        transition: &Self::TransitionId,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        if identity == self.identity_limits() {
            self.transition_key(transition)
        } else {
            crate::simulation::key::canonical_bytes(transition, identity)
        }
    }

    fn successors(
        &self,
        state: &Self::State,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop> {
        walk::expand_state(self, state, None)
    }

    /// FR-162: symmetry, partial-order reduction and state constraints.
    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions {
            symmetry: true,
            partial_order: true,
            constraint: true,
        }
    }

    fn canonical(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
    ) -> Option<Result<(Self::State, Permutation), ExpansionStop>> {
        Some(self.canonicalise(state, group))
    }

    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
    ) -> Option<Result<(Self::State, Permutation), ModelKeyExpansionError>> {
        Some(self.canonicalise_with_identity(state, group, identity))
    }

    fn holds_constraint(
        &self,
        state: &Self::State,
        constraint: &str,
    ) -> Option<Result<ConstraintValue, ExpansionStop>> {
        Some(self.constraint_value(state, constraint))
    }

    /// FR-634: the invariant findings of `state` alone, `None` for a package
    /// declaring no invariant and no member bound.
    fn state_findings(
        &self,
        state: &Self::State,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionStop>> {
        (!self.clauses.invariants.is_empty() || !self.member_bounds.is_empty())
            .then(|| self.invariant_findings_alone(state))
    }

    /// FR-634: every invariant of `state` undetermined with `stop`'s cause,
    /// and its member-bound findings; empty when its objects cannot be
    /// referenced, so no object can be named.
    fn stopped_findings(&self, state: &Self::State, stop: ExpansionStop) -> Vec<Self::Finding> {
        contracts::stopped_invariants(self, state, stop.cause).unwrap_or_default()
    }

    /// FR-162: [`ModelSystem::footprint`], which reads the transition alone.
    fn footprint(
        &self,
        transition: &Self::TransitionId,
    ) -> Option<Result<Footprint, ExpansionStop>> {
        Some(
            ModelSystem::footprint(self, transition).map_err(|_| ExpansionStop {
                allocation_requested: None,
                cause: BROKEN,
                limit: None,
            }),
        )
    }
}

impl<Binding: BoundScalarEvaluator> TransitionSystem for BoundModelSystem<'_, Binding> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;
    type InitialError = ExpansionStop;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        self.system.initial_iter()
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    fn packed_state(&self, state: &Self::State) -> Option<crate::simulation::PackedPayload> {
        self.system.packed_state(state)
    }

    fn restore_packed_state(
        &self,
        payload: &crate::simulation::PackedPayload,
    ) -> Option<Result<Self::State, ExpansionStop>> {
        self.system.restore_packed_state(payload)
    }

    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.encoded_state_key(state, identity)
    }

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
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop> {
        walk::expand_state_with_binding(&self.system, state, None, Some(&self.binding))
    }

    fn offered_reductions(&self) -> OfferedReductions {
        self.system.offered_reductions()
    }

    fn canonical(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
    ) -> Option<Result<(Self::State, Permutation), ExpansionStop>> {
        <ModelSystem<'_> as TransitionSystem>::canonical(&self.system, state, group)
    }

    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
    ) -> Option<Result<(Self::State, Permutation), ModelKeyExpansionError>> {
        self.system.canonical_with_identity(state, group, identity)
    }

    fn holds_constraint(
        &self,
        state: &Self::State,
        constraint: &str,
    ) -> Option<Result<ConstraintValue, ExpansionStop>> {
        self.system.holds_constraint(state, constraint)
    }

    fn footprint(
        &self,
        transition: &Self::TransitionId,
    ) -> Option<Result<Footprint, ExpansionStop>> {
        <ModelSystem<'_> as TransitionSystem>::footprint(&self.system, transition)
    }

    fn state_findings(
        &self,
        state: &Self::State,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionStop>> {
        (!self.system.clauses.invariants.is_empty() || !self.system.member_bounds.is_empty()).then(
            || {
                let mut walk = walk::walk_of(&self.system, state, None)?;
                walk.evaluator_binding = Some(&self.binding);
                contracts::invariants_alone(&walk)
            },
        )
    }

    fn stopped_findings(&self, state: &Self::State, stop: ExpansionStop) -> Vec<Self::Finding> {
        contracts::stopped_invariants(&self.system, state, stop.cause).unwrap_or_default()
    }
}

impl<'a, Binding: BoundScalarEvaluator> ExecutionModelSystem<'a> for BoundModelSystem<'a, Binding> {
    fn model_system(&self) -> &ModelSystem<'a> {
        BoundModelSystem::model_system(self)
    }

    fn into_shared_model_system(self) -> std::sync::Arc<ModelSystem<'a>> {
        self.into_shared_unbound()
    }

    fn successors_for_execution(
        &self,
        state: &ModelSimState,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
        self.successors_enforced(state)
    }

    fn successors_for_execution_with_cancel(
        &self,
        state: &ModelSimState,
        cancel: &filament_exact::Cancel,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
        walk::expand_state_with_binding_and_cancel(
            self.model_system(),
            state,
            None,
            Some(cancel),
            Some(&self.binding),
        )
    }

    fn state_graph_predicates_for_execution(
        &self,
        state: &ModelSimState,
        predicates: &[(
            &filament_checked::model::state_graph::CheckedStateGraphClaim,
            filament_checked::model::state_graph::PredicateRole,
            Option<&ObjectReference>,
        )],
        cancel: &filament_exact::Cancel,
        limits: &crate::execution::CallLimits,
    ) -> Result<Vec<PredicateReading>, ExpansionStop> {
        self.system.state_graph_predicates_with_evaluator(
            state,
            predicates,
            cancel,
            &self.binding,
            limits,
        )
    }

    fn terminal_class_for_execution(
        &self,
        state: &ModelSimState,
        has_successor: bool,
        limits: &crate::execution::CallLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<crate::simulation::model::TerminalClass, ExpansionStop> {
        self.terminal_class_with_binding(state, has_successor, limits, cancel)
    }

    fn bind_letters<'s>(
        &'s self,
        letters: &'s dyn crate::model_subject::ModelLetters,
        limits: crate::execution::CallLimits,
        cancel: &'s filament_exact::Cancel,
    ) -> Result<
        Option<Box<dyn crate::model_subject::ModelLetters + 's>>,
        filament_eval::UnsupportedEntry,
    > {
        letters
            .with_execution_binding(&self.binding, limits, cancel)
            .map(Some)
    }
}

impl<'a> ExecutionModelSystem<'a> for ModelSystem<'a> {
    fn model_system(&self) -> &ModelSystem<'a> {
        self
    }

    fn into_shared_model_system(self) -> std::sync::Arc<ModelSystem<'a>> {
        std::sync::Arc::new(self)
    }

    fn successors_for_execution(
        &self,
        state: &ModelSimState,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
        self.successors(state)
    }

    fn successors_for_execution_with_cancel(
        &self,
        state: &ModelSimState,
        cancel: &filament_exact::Cancel,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
        walk::expand_state_with_cancel(self, state, None, Some(cancel))
    }

    fn state_graph_predicates_for_execution(
        &self,
        state: &ModelSimState,
        predicates: &[(
            &filament_checked::model::state_graph::CheckedStateGraphClaim,
            filament_checked::model::state_graph::PredicateRole,
            Option<&ObjectReference>,
        )],
        cancel: &filament_exact::Cancel,
        _limits: &crate::execution::CallLimits,
    ) -> Result<Vec<PredicateReading>, ExpansionStop> {
        self.state_graph_predicates_with_cancel(state, predicates, cancel)
    }

    fn terminal_class_for_execution(
        &self,
        state: &ModelSimState,
        has_successor: bool,
        _limits: &crate::execution::CallLimits,
        _cancel: &filament_exact::Cancel,
    ) -> Result<crate::simulation::model::TerminalClass, ExpansionStop> {
        self.terminal_class(state, has_successor)
    }

    fn bind_letters<'s>(
        &'s self,
        _letters: &'s dyn crate::model_subject::ModelLetters,
        _limits: crate::execution::CallLimits,
        _cancel: &'s filament_exact::Cancel,
    ) -> Result<
        Option<Box<dyn crate::model_subject::ModelLetters + 's>>,
        filament_eval::UnsupportedEntry,
    > {
        Ok(None)
    }
}

/// A model view used to generate a claim's cases without enforcing the claim
/// itself as a precondition or postcondition of the transition relation.
pub(super) struct ModelRunView<'s, 'a> {
    system: &'s ModelSystem<'a>,
    omitted_clause: Option<NodeKey>,
    initial_override: Option<ModelSimState>,
}

impl<'s, 'a> ModelRunView<'s, 'a> {
    pub(super) fn new(system: &'s ModelSystem<'a>, omitted_clause: Option<NodeKey>) -> Self {
        Self {
            system,
            omitted_clause,
            initial_override: None,
        }
    }

    pub(super) fn transition_key(
        &self,
        transition: &ModelTransition,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.transition_key(transition)
    }
}

impl TransitionSystem for ModelRunView<'_, '_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionStop;

    #[implements("FR-752-AC-12")]
    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        let states: Box<dyn Iterator<Item = Result<ModelSimState, ExpansionStop>> + '_> =
            match &self.initial_override {
                Some(state) => Box::new(std::iter::once(Ok(state.clone()))),
                None => self.system.generated_initial(),
            };
        states
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    #[implements("FR-101-AC-21")]
    fn packed_state(&self, state: &Self::State) -> Option<crate::simulation::PackedPayload> {
        self.system.packed_state(state)
    }

    #[implements("FR-101-AC-21")]
    fn restore_packed_state(
        &self,
        payload: &crate::simulation::PackedPayload,
    ) -> Option<Result<Self::State, ExpansionStop>> {
        self.system.restore_packed_state(payload)
    }

    #[implements("FR-101-AC-2")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.encoded_state_key(state, identity)
    }

    #[implements("FR-101-AC-1")]
    fn encoded_transition_key(
        &self,
        transition: &Self::TransitionId,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.encoded_transition_key(transition, identity)
    }

    #[implements("FR-752-AC-22")]
    fn successors(
        &self,
        state: &Self::State,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop> {
        if self.system.initial_domain {
            return walk::expand_state_for_test(self.system, state, self.omitted_clause.as_ref());
        }
        match &self.omitted_clause {
            Some(clause) => walk::expand_state_omitting_clause(self.system, state, clause),
            None => self.system.successors(state),
        }
    }

    #[implements("FR-752-AC-22")]
    fn state_findings(
        &self,
        state: &Self::State,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionStop>> {
        if self.system.initial_domain {
            None
        } else {
            self.system.state_findings(state)
        }
    }

    #[implements("FR-752-AC-22")]
    fn stopped_findings(&self, state: &Self::State, stop: ExpansionStop) -> Vec<Self::Finding> {
        if self.system.initial_domain {
            Vec::new()
        } else {
            self.system.stopped_findings(state, stop)
        }
    }
}

/// The identity limits `explore_model` and `sample_model` encode under.
fn identity_limits() -> IdentityLimits {
    IdentityLimits::default()
}

/// FR-101's requires-bound pre-check over `system`'s [`ModelSystem::domains`]
/// alone, with no state explored (ADR-018 "EN-1 pre-check").
///
/// # Errors
///
/// [`NotSimulated::RequiresBound`] when a root is unbounded;
/// [`NotSimulated::Extent`] when classification stops.
pub fn check_model_bounds(
    system: &ModelSystem<'_>,
    position_limit: u64,
) -> Result<(), NotSimulated> {
    check_model_bounds_with_clock_selectors(system, position_limit, None)
}

#[implements("FR-120-AC-38", "FR-752-AC-12")]
fn check_model_bounds_with_clock_selectors(
    system: &ModelSystem<'_>,
    position_limit: u64,
    selectors: Option<&domain::ClockSelectorMaxima>,
) -> Result<(), NotSimulated> {
    use fsl_semantics::family::ClaimExtent;
    let roots = system.rooted_domains();
    let borrowed: Vec<_> = roots
        .iter()
        .map(|(node, path, value_type)| (node.clone(), path.clone(), value_type))
        .collect();
    let extent = fsl_semantics::family::classify_extent_at(&borrowed, system.types, position_limit)
        .map_err(NotSimulated::Extent)?;
    let extent = if system.initial_domain {
        let mut domains: BTreeMap<_, _> = match extent {
            ClaimExtent::Bounded => BTreeMap::new(),
            ClaimExtent::Unbounded(domains) => domains
                .iter()
                .map(|(key, kind)| (key.clone(), kind))
                .collect(),
        };
        for population in &system.populations {
            if system.universes.contains_key(&population.key) {
                continue;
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
                let canonical = system
                    .model
                    .overlapping_populations(member.clone())
                    .iter()
                    .filter_map(|domain| system.model.population_domain_key(domain))
                    .find(|key| matches!(key, DomainKey::Population { ordinal: actual, .. } if usize::try_from(*actual).ok() == Some(ordinal)));
                if let Some(key) = canonical {
                    if let Ok(node) =
                        fsl_semantics::model::key::population_node_key(&population.key)
                    {
                        domains.remove(&DomainKey::Node {
                            node,
                            path: Vec::new(),
                        });
                    }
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
    let clock_references = clock_reference_domains(system, &roots, selectors);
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
) -> Vec<crate::simulation::ClockReferenceDomain> {
    use filament_semantic_value::bound::DomainKey;
    // Use original member types: finite composite roots may have been reduced
    // to Boolean by the ordinary classifier, while still carrying references.
    let generated = system.generation_domains();
    let mut clock_references = Vec::new();
    for (node, base, classified_type) in roots {
        let value_type = generated
            .iter()
            .find(|(actual, path, _)| actual == node && path == base)
            .map_or(classified_type, |(_, _, original)| original);
        for path in domain::clock_reference_paths(value_type, system.types) {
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
    clock_references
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
) -> Result<Exploration<ModelFinding>, NotSimulated> {
    check_model_bounds(system, position_limit)?;
    let domains = system.rooted_domains();
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    crate::simulation::not_simulated::check_requires_bound(&roots, system.types, position_limit)?;
    explore(
        system,
        limits,
        identity_limits(),
        None,
        system.successor_order(),
        poll,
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
) -> Result<ModelTrace, ModelSampleError> {
    sample_model_with_omitted_clause(
        system,
        position_limit,
        sampler,
        seed,
        trace,
        max_steps,
        None,
    )
}

#[implements("FR-752-AC-12")]
#[implements("FR-752-AC-22")]
pub(super) fn sample_model_with_omitted_clause(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    seed: u64,
    trace: u64,
    max_steps: usize,
    omitted_clause: Option<NodeKey>,
) -> Result<ModelTrace, ModelSampleError> {
    check_model_bounds(system, position_limit)?;
    let domains = system.rooted_domains();
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    let mut view = ModelRunView::new(system, omitted_clause.clone());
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
            )
            .map_err(NotSimulated::native_construction)?
            .ok_or(NotSimulated::EmptyInitial)?,
        );
    }
    let trace = if system.initial_domain {
        crate::simulation::sample::sample_request_from_initial_domain(
            &view,
            SampleRequest {
                domains: &roots,
                types: system.types,
                position_limit,
                sampler,
                seed,
                trace,
                max_steps,
                identity: identity_limits(),
            },
            system.successor_order(),
        )
    } else {
        crate::simulation::sample::sample_request_using(
            &view,
            SampleRequest {
                domains: &roots,
                types: system.types,
                position_limit,
                sampler,
                seed,
                trace,
                max_steps,
                identity: identity_limits(),
            },
            |_, _| false,
            |state, _| expand_under(&view, state, identity_limits(), system.successor_order()),
        )
    }?;
    replay_model_trace(&view, &trace).map_err(|error| match error {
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
    let effects = effects_of_with_omitted_clause(
        system,
        &trace,
        omitted_clause.as_ref(),
        view.initial_override.as_ref(),
    )?;
    let boundary_partitions = system.boundary_partitions();
    let initial_context = TraceInitial {
        root: view.initial_override.clone().map(std::sync::Arc::new),
        draw: trace
            .provenance
            .as_ref()
            .filter(|_| view.initial_override.is_some())
            .map(|p| (p.sampler.clone(), p.seed, p.trace)),
        max_states: None,
    };
    Ok(ModelTrace {
        initial_context,
        trace,
        effects,
        attempted: None,
        boundary_partitions,
    })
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
    fails: impl FnMut(&ModelTrace) -> bool,
) -> Result<ModelTrace, ModelShrinkError> {
    shrink_model_trace_with_omitted_clause(system, trace, None, fails)
}

#[implements("FR-752-AC-22")]
pub(super) fn shrink_model_trace_with_omitted_clause(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    omitted_clause: Option<NodeKey>,
    mut fails: impl FnMut(&ModelTrace) -> bool,
) -> Result<ModelTrace, ModelShrinkError> {
    let view = trace_view(
        system,
        &trace.trace,
        &trace.initial_context,
        omitted_clause.clone(),
    )?;
    replay_model_trace(&view, &trace.trace).map_err(|error| match error {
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
    if !fails(trace) {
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
            )?
            else {
                continue;
            };
            if fails(&candidate) {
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
            let expansion = expand_under(
                &view,
                &states[index],
                identity_limits(),
                system.successor_order(),
            )
            .map_err(|refusal| {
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
            )?
            else {
                continue;
            };
            if fails(&candidate) {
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
) -> Result<Option<(ModelTrace, Vec<ModelSimState>)>, ModelShrinkError> {
    let header = Trace {
        initial: initial_key.clone(),
        steps: Vec::new(),
        findings: Vec::new(),
        provenance: provenance.cloned(),
    };
    let mut view = trace_view(system, &header, context, omitted_clause.cloned())?;
    let mut current = if let Some(root) = view.initial_override.clone() {
        Some(root)
    } else {
        sorted_initial(&view, identity_limits())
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
        let (successors, at_state) =
            match expand_under(&view, &current, identity_limits(), system.successor_order())
                .map_err(|refusal| {
                    ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                })? {
                Expanded::Successors {
                    successors,
                    findings,
                } => (successors, findings),
                Expanded::Stopped(stop) => {
                    if index < requested.len() {
                        return Ok(None);
                    }
                    let state_findings = view.findings_at_stop(&current);
                    if let Ok(state_findings) =
                        fsl_foundation::NonEmptyVec::try_from_vec(state_findings)
                    {
                        let (_, state_key) = system
                            .state_key(
                                &current,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                            )
                            .map_err(|refusal| {
                                ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                            })?;
                        findings.push(StateFindings {
                            state: state_key,
                            depth: index,
                            findings: state_findings,
                        });
                    }
                    stopped = Some(StopReason::Stopped(stop.cause));
                    break;
                }
            };
        if let Ok(at_state) = fsl_foundation::NonEmptyVec::try_from_vec(at_state) {
            let (_, state_key) = system
                .state_key(
                    &current,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map_err(|refusal| {
                    ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                })?;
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
    replay_model_trace(&view, &trace).map_err(|error| match error {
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
    )
    .map_err(|error| match error {
        ModelSampleError::NotSimulated(cause) => ModelShrinkError::NotSimulated(cause),
        ModelSampleError::Replay(cause) => ModelShrinkError::Replay(cause),
        ModelSampleError::FindingComparison(cause) => ModelShrinkError::FindingComparison(cause),
    })?;
    let boundary_partitions = system.boundary_partitions();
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
/// the discovery tree and charging `meter` for every expansion and every
/// stored state and edge.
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
    meter: &mut filament_exact::Meter,
    poll: impl FnMut() -> bool,
) -> Result<crate::simulation::Enumeration<ModelTransition, ModelFinding>, NotSimulated> {
    let domains = system.rooted_domains();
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
        meter,
        poll,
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
/// the meter refused before every requested trace was drawn in full.
pub struct SampledDraw {
    /// The traces drawn, the last one cut short when `stopped` is set.
    pub traces: Vec<Trace<ModelTransition, ModelFinding>>,
    /// What the traces visited.
    pub coverage: crate::simulation::Coverage,
    /// The meter's refusal, when it stopped the run.
    pub stopped: Option<filament_exact::Incomplete>,
    /// For each trace, the budget its final stopped expansion ran out of;
    /// `None` for a trace that no expansion stopped or whose stop names none.
    pub stop_limits: Vec<Option<ExpansionLimit>>,
}

/// FSL FR-634's sampled runs over `system`: `runs.samples` traces drawn by
/// `sampler` (the `filament.simulation.sampler/v1` generator) under
/// `runs.seed`, in trace-index order, with the coverage they visited.
///
/// Every state a trace reaches is charged to `meter` (`graph.edge`) before
/// the sampler draws from it, and every finished trace's retained keys
/// (`graph.result-retain`, their bytes), so the traces held never outgrow
/// the request's accounting limits: a refused charge ends the trace there
/// and the run, and [`SampledDraw::stopped`] names the counter. `poll` is
/// called once per trace; returning `true` stops before that trace.
///
/// # Errors
///
/// [`NotSimulated`] as `sample_request` returns it.
pub fn sample_model_runs(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    runs: SampledRuns,
    meter: &mut filament_exact::Meter,
    mut poll: impl FnMut() -> bool,
) -> Result<SampledDraw, NotSimulated> {
    use filament_exact::{length_amount, Charge, ChargePoint};
    check_model_bounds(system, position_limit)?;
    let domains = system.rooted_domains();
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    let mut traces = Vec::new();
    let mut stop_limits = Vec::new();
    let mut stopped = None;
    for trace in 0..runs.samples {
        if poll() {
            break;
        }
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
            |_, _| match meter.charge(Charge::new(ChargePoint::GraphEdge)) {
                Ok(()) => false,
                Err(incomplete) => {
                    stopped = Some(incomplete);
                    true
                }
            },
            |state, _| expand_under(system, state, identity_limits(), system.successor_order()),
            |observation| {
                if let crate::simulation::sample::SampleExpansion::Stopped(stop) =
                    &observation.expansion
                {
                    stop_limit = stop.limit;
                }
                crate::simulation::sample::ObserverDecision::Continue
            },
        )?;
        stop_limits.push(stop_limit);
        let retained = std::iter::once(&drawn.initial)
            .chain(drawn.steps.iter().map(|step| &step.key))
            .map(|key| length_amount(key.as_bytes().len()))
            .fold(0u64, u64::saturating_add);
        if stopped.is_none() {
            if let Err(incomplete) =
                meter.charge(Charge::new(ChargePoint::GraphResultRetain).results(retained))
            {
                stopped = Some(incomplete);
            }
        }
        traces.push(drawn);
        if stopped.is_some() {
            break;
        }
    }
    let coverage = crate::simulation::sampled_coverage(system, &traces, identity_limits())?;
    Ok(SampledDraw {
        traces,
        coverage,
        stopped,
        stop_limits,
    })
}

pub(super) type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;

/// Expand the visited model state and order its successors under live cancellation.
#[implements("FR-166-AC-1")]
fn ordered_model_expansion(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    cancel: Option<&filament_exact::Cancel>,
) -> Result<
    Expanded<ModelTransition, ModelSimState, ModelFinding>,
    fsl_foundation::diagnostic::EncodingRefusal,
> {
    order_expansion(
        system,
        walk::expand_state_with_cancel(system, state, None, cancel),
        identity_limits(),
        system.successor_order(),
    )
}

/// The seeded model walk's limits and draw identity.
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
    /// The run's cancellation handle, polled during expansion.
    pub cancel: Option<&'a filament_exact::Cancel>,
}

/// [`sample_model_walk`] with the already encoded state key at each visited
/// position and canonical ordered expansions.
///
/// # Errors
/// The same admission and encoding refusals as [`sample_model_walk`].
pub fn sample_model_walk_keyed(
    system: &ModelSystem<'_>,
    initial: usize,
    settings: ModelWalkSettings<'_>,
    end: impl FnMut(&ModelSimState, &crate::simulation::StateKey) -> bool,
) -> Result<Trace<ModelTransition, ModelFinding>, NotSimulated> {
    let start = system
        .generated_initial_at(initial)
        .map_err(NotSimulated::native_construction)?
        .ok_or(NotSimulated::EmptyInitial)?;
    let view = OneInitial { system, start };
    check_model_bounds(system, settings.position_limit)?;
    let domains = system.rooted_domains();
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
        |state, _| ordered_model_expansion(system, state, settings.cancel),
    )
}

/// FR-166's incremental model walk with canonical expansions. The
/// observer sees every visited state after its expansion and before the next
/// successor is selected.
pub fn sample_model_walk_observed_keyed(
    system: &ModelSystem<'_>,
    initial: &ModelSimState,
    settings: ModelWalkSettings<'_>,
    observer: impl FnMut(
        &SampleObservation<'_, ModelSimState, ModelTransition, ModelFinding>,
    ) -> ObserverDecision,
) -> Result<ObservedSample<ModelTransition, ModelFinding>, NotSimulated> {
    let view = OneInitial {
        system,
        start: initial.clone(),
    };
    check_model_bounds(system, settings.position_limit)?;
    let domains = system.rooted_domains();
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
        |state, _| ordered_model_expansion(system, state, settings.cancel),
        observer,
    )
}

/// The keyed observed model walk for a selected execution system. Structural
/// metadata supplies domains, keys, limits and ordering; each expansion is
/// evaluated through that worker's prepared execution binding.
pub fn sample_model_walk_observed_keyed_for_execution<'a, System>(
    system: &System,
    initial: &ModelSimState,
    settings: ModelWalkSettings<'_>,
    observer: impl FnMut(
        &SampleObservation<'_, ModelSimState, ModelTransition, ModelFinding>,
    ) -> ObserverDecision,
) -> Result<ObservedSample<ModelTransition, ModelFinding>, NotSimulated>
where
    System: ExecutionModelSystem<'a>,
{
    let structural = system.model_system();
    let view = OneInitial {
        system: structural,
        start: initial.clone(),
    };
    check_model_bounds(structural, settings.position_limit)?;
    let domains = structural.rooted_domains();
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    sample_request_observed_using(
        &view,
        SampleRequest {
            domains: &roots,
            types: structural.types,
            position_limit: settings.position_limit,
            sampler: settings.sampler,
            seed: settings.seed,
            trace: settings.trace,
            max_steps: settings.max_steps,
            identity: identity_limits(),
        },
        |state, _| {
            order_expansion(
                structural,
                settings.cancel.map_or_else(
                    || system.successors_for_execution(state),
                    |cancel| system.successors_for_execution_with_cancel(state, cancel),
                ),
                identity_limits(),
                structural.successor_order(),
            )
        },
        observer,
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

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        std::iter::once(Ok(self.start.clone()))
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    #[implements("FR-101-AC-2")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.encoded_state_key(state, identity)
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
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop> {
        self.system.successors(state)
    }
}

/// FR-166: FR-101's sampled trace over the view of `system` whose only
/// initial state is the subject's initial state `initial` (its index in the
/// subject's initial list), ending at the first state where `end` holds
/// ([`crate::simulation::sample_request_until`]). `end` reads each state the walk visits, in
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
    mut end: impl FnMut(&ModelSimState) -> bool,
) -> Result<Trace<ModelTransition, ModelFinding>, NotSimulated> {
    let start = system
        .generated_initial_at(initial)
        .map_err(NotSimulated::native_construction)?
        .ok_or(NotSimulated::EmptyInitial)?;
    let view = OneInitial { system, start };
    check_model_bounds(system, position_limit)?;
    let domains = system.rooted_domains();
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
    crate::simulation::sample::sample_request_using(
        &view,
        request,
        |state, _| end(state),
        |state, _| ordered_model_expansion(system, state, None),
    )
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
) -> Result<Vec<StepEffect>, ModelSampleError> {
    let mut view = ModelRunView::new(system, omitted_clause.cloned());
    view.initial_override = initial.cloned();
    let identity = identity_limits();
    let encoding = |error| ModelSampleError::NotSimulated(NotSimulated::KeyEncoding(error));
    let mut current = sorted_initial(&view, identity)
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
            expand_under(&view, &current, identity, system.successor_order()).map_err(encoding)?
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

/// A synthesized state's observation document reference. The state key is
/// retained by the enclosing finding, so the source label is stable and
/// carries no duplicate content identity.
#[implements("FR-101-AC-2")]
fn state_document() -> DocumentRef {
    match state_document_using(|text| Ok::<_, std::convert::Infallible>(text.to_owned())) {
        Ok(document) => document,
        Err(never) => match never {},
    }
}

#[implements("FR-226-AC-13")]
fn state_document_using<E>(
    mut text: impl FnMut(&str) -> Result<String, E>,
) -> Result<DocumentRef, E> {
    Ok(DocumentRef {
        authority: text("filament")?,
        identity: text("filament.simulation.state")?,
    })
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

    pub(super) fn iter(&self) -> impl Iterator<Item = filament_exact::Value> + '_ {
        (0..self.cardinality).map_while(|index| self.domain.nth(index))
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
) -> Vec<InitialStage> {
    counts
        .iter()
        .filter(|(_, field, _, _)| !clock_size::selected_map(size_places, &field.key))
        // A nested subject emits all count choices jointly. Optional clock
        // bits remain independent data in the original initial-state domain.
        .filter(|(_, field, _, _)| !joint || matches!(&field.value_type, ValueType::Collection(ty) if ty.element() == &ValueType::Boolean))
        .map(|(type_key, field, min, max)| {
            // A `Sequence<Option<Clock>>`'s bits: every sequence of `min` to
            // `max` bits, each element's initial presence ranging over both.
            let bits = matches!(field.value_type, ValueType::Collection(_))
                .then(|| {
                    domain::Domain::of(&field.value_type, &[], types, &domain::RecordOrders::new())
                })
                .flatten();
            let values = bits.unwrap_or_else(|| domain::Domain::Int {
                lower: filament_exact::Integer::from(*min),
                len: (u128::from(max.unwrap_or(*min)) + 1).saturating_sub(u128::from(*min)),
            });
            InitialStage {
                type_key: type_key.clone(),
                field: field.key.clone(),
                values,
            }
        })
        .collect()
}

/// `state` under each of the combinations `stage` ranges over its holders, the
/// first holder varying slowest, produced one at a time.
#[implements("FR-126-AC-26")]
#[implements("FR-226-AC-9")]
fn ranged<'s>(
    state: ModelSimState,
    stage: &'s InitialStage,
) -> Box<dyn Iterator<Item = ModelSimState> + 's> {
    Box::new(initial_domain::ranged::ordinary(state, stage))
}

/// Every state of `base` under every combination of `stages`, in `stages`
/// order: each stage's combinations of a state follow it in place.
#[implements("FR-126-AC-26")]
fn generated<'s>(
    base: &'s [ModelSimState],
    stages: &'s [InitialStage],
    #[cfg(feature = "test-support")] generated_initial: &'s std::sync::atomic::AtomicU64,
) -> Box<dyn Iterator<Item = ModelSimState> + 's> {
    let states = base
        .iter()
        .flat_map(move |state| Staged::new(state.clone(), stages));
    #[cfg(feature = "test-support")]
    let states = states.inspect(|_| {
        let _ = generated_initial.try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |count| Some(count.saturating_add(1)),
        );
    });
    Box::new(states)
}

/// One state under every combination of `stages`, depth first: the first
/// stage's combinations vary slowest. One open [`ranged`] iterator per stage
/// entered sits on a heap stack, so pulling or dropping it uses a fixed
/// native stack however many stages there are.
struct Staged<'s> {
    stages: &'s [InitialStage],
    /// `levels[i]` yields the states after stage `i` of the state it opened
    /// from.
    levels: Vec<Box<dyn Iterator<Item = ModelSimState> + 's>>,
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
                levels: vec![ranged(state, stage)],
                unstaged: None,
            },
        }
    }
}

impl Iterator for Staged<'_> {
    type Item = ModelSimState;

    fn next(&mut self) -> Option<ModelSimState> {
        if let Some(state) = self.unstaged.take() {
            return Some(state);
        }
        loop {
            let entered = self.levels.len();
            let state = match self.levels.last_mut()?.next() {
                Some(state) => state,
                None => {
                    self.levels.pop();
                    continue;
                }
            };
            match self.stages.get(entered) {
                Some(stage) => self.levels.push(ranged(state, stage)),
                None => return Some(state),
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
    fn through<'s>(
        state: ModelSimState,
        stages: &'s [InitialStage],
    ) -> Box<dyn Iterator<Item = ModelSimState> + 's> {
        match stages.split_first() {
            None => Box::new(std::iter::once(state)),
            Some((stage, rest)) => {
                Box::new(ranged(state, stage).flat_map(move |next| through(next, rest)))
            }
        }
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
                    let state = base(objects);
                    let expected: Vec<String> = through(state.clone(), &stages)
                        .map(|state| shown(&state))
                        .collect();
                    let actual: Vec<String> = Staged::new(state, &stages)
                        .map(|state| shown(&state))
                        .collect();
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
                let mut states = Staged::new(base(1), &stages);
                assert!(states.next().is_some());
                assert!(states.next().is_none());
                let mut dropped = Staged::new(base(1), &stages);
                assert!(dropped.next().is_some());
                drop(dropped);
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}

#[cfg(test)]
mod key_purpose_tests;
