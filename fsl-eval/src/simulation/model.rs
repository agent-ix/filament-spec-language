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
mod claim_expansions;
#[cfg(feature = "test-support")]
pub use claim_expansions::{take_expansion_counts, ExpansionCounts};
pub use claim_expansions::{CheckerExpansions, ExpansionReader};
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
pub(crate) mod encode;
#[cfg(test)]
mod environment_owner_tests;
mod footprints;
#[cfg(test)]
mod origin_custody_tests;
pub(crate) use footprints::universe::UniverseError;
mod guard;
pub use guard::{guard_stop, GuardSite, GuardStop};
mod frames;
mod initial_domain;
mod input;
pub(super) mod native_expansion;
pub mod native_ir;
mod nested_shape;
use native_ir::{
    NativeClause, NativeIrExportError, NativeIrNodeIdentity, NativeIrUnsupported,
    NativeObservation, NativeParameter, NativeReferenceIdentity, NativeSourceLocus,
    NativeStateLayout, NativeValueDomain,
};
mod plan_native;
/// Native timestamp constraints over the caller's exact zone representation.
pub mod plan_zone;
mod relation_input;
pub use input::{
    BodyReads, ModelCheckInput, ModelEvaluator, ModelTerminal, ModelTerminalDeclaration,
    PackageModelInput, PackageRewards, PendingClauseForm, PendingPackageForm, PreparedTimedSource,
    ProbabilityPredicateInput, ProtocolDefinition, ProtocolNodeReadError, ReferenceBudget,
    ReferenceExecution, StateClauseEntry, TaskProductSelection, TerminalWhen,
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
pub use packed::{PackedLayout, PackedModelSnapshot, PackedModelState};
#[cfg(feature = "test-support")]
pub use product_packed::test_support::{
    observe_first_backed_product_decline, observe_product_charges, observe_product_packing,
    product_packing_events, record_native_product_state, record_product_charge,
    ProductPackingEvents, ProductRouteCharge,
};
pub use product_packed::{PackedProductDirectory, PreparedProductDirectory};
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
pub use key_budget::{ModelKeyError, ModelKeyExpansionError};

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
use crate::simulation::order::{expand, sorted_initial, Expanded};
use crate::simulation::protocol::WeakAccessShape;
use crate::simulation::reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryGroup,
};
use crate::simulation::sample::{
    sample_request, sample_request_observed_using, sample_request_until, ObservedSample,
    ObserverDecision, SampleObservation, SampleRequest,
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
    run_value_bytes, typed_value_json, typed_value_json_with_enum_members, value_json, ModelKey,
    RunValueContext,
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
pub use refine::{AdmittedInitials, GeneratedInitial, RowReading, StateObservation};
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
            ExpansionFailure::Fault(code) => Self::Stopped(code),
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
    key: DeclarationKey,
    name: String,
    declaring: EffectiveId,
    declaration: &'a OperationDeclaration,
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

/// FR-120 transition system for exploring one checked package's state family.
///
/// The explicit engine can install one prepared provider that replaces only
/// this system's successor generation. The provider must return complete
/// transitions, states and findings; a runtime refusal is never permission to
/// rerun the reference interpreter.
pub trait NativeSuccessorKernel: Send + Sync {
    /// Evaluate at most one event in the permanent finite expansion seam.
    /// The backend stores any unfinished work in caller-owned scratch.
    #[doc(hidden)]
    fn next_finite_event(
        &self,
        _system: &ModelSystem<'_>,
        _parent: crate::execution::PackedParent<'_>,
        _candidate: u64,
        _scratch: &mut crate::execution::BackendScratch,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Option<crate::execution::StepEventV1>, crate::execution::FiniteExecutionError> {
        Err(crate::execution::FiniteExecutionError::Unavailable)
    }

    /// Resolve the checked occurrence indexed by a finite event.
    #[doc(hidden)]
    fn finite_source_occurrence(&self, _index: u64) -> Option<&native_ir::NativeSourceLocus> {
        None
    }

    /// Produce one complete expansion from the compiled checked model.
    fn successors(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure> {
        native_expansion::collect(self, system, state, ctx)
    }

    /// Visit accepted packed successors in one expansion of the parent.
    /// The provider charges each invocation and frame candidate once,
    /// including rejects. The visitor runs before the next candidate and may
    /// stop the expansion. `None` marks a provider without this capability.
    fn expand_live(
        &self,
        _system: &ModelSystem<'_>,
        _parent: native_expansion::NativeExpansionParent<'_>,
        _ctx: &mut EvalContext<'_>,
        _visit: &mut native_expansion::NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, native_expansion::NativeExpansionStop>> {
        None
    }

    /// Optional object-safe capability for bounded CPU-prepared postcondition
    /// checks. Providers without this capability refuse by default; it grants
    /// no authority over frame enumeration, writes, charging, settlement or
    /// counterexample replay.
    fn candidate_phase_verifier(&self) -> Option<&dyn native_ir::NativeCandidatePhaseVerifier> {
        None
    }

    /// Visit bounded postcondition pages in parent and candidate order.
    fn visit_postcondition_range(
        &self,
        _system: &ModelSystem<'_>,
        _parents: &native_ir::NativeParentRange,
        _range: native_ir::NativeCandidateRange,
        _ctx: &mut EvalContext<'_>,
        _visit: &mut native_ir::NativePostconditionVisitor<'_>,
    ) -> Option<Result<(), native_ir::NativeCandidatePhaseStop>> {
        None
    }
}

/// A safe compiler for a completely admitted native finite-model profile.
///
/// The explicit engine owns route selection, preparation limits and the
/// no-fallback rule. A compiler owns only lowering the accepted IR and
/// returning a successor provider; it cannot change search or settlement.
pub trait NativeKernelCompiler: Send + Sync + std::fmt::Debug {
    /// Compile a fully admitted model IR under the caller's preparation meter.
    fn compile(
        &self,
        ir: native_ir::NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<std::sync::Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError>;
}

/// The backend-neutral work and code-output charges a native compiler makes.
pub trait NativeKernelPreparationMeter {
    /// Charge one bounded preparation visit.
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped>;

    /// Reserve an exact emitted code/output chunk before retaining it.
    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped>;
}

/// A stop observed while charging native compiler preparation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeKernelPreparationStopped;

/// A native compiler failure distinct from a caller preparation stop.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeKernelCompileError {
    /// The backend could not initialize a host executable module.
    Target,
    /// The admitted IR could not be lowered consistently.
    MalformedIr,
    /// The backend could not retain or finalize generated code.
    Backend,
    /// The meter stopped before compilation completed.
    PreparationStopped,
}

/// One expansion's native candidate meter, backed by EN-1's existing
/// `expansion.max_candidates` dispatch and cancellation accounting.
pub struct NativeCandidateMeter {
    inner: walk::CandidateCount,
}

impl NativeCandidateMeter {
    /// Charge one native candidate or candidate/result pair through the same
    /// route-level dispatch counter as the reference frame walker.
    pub fn charge(&mut self, ctx: &mut EvalContext<'_>) -> Result<(), ExpansionFailure> {
        self.inner.charge(ctx)
    }

    /// Candidates charged in this expansion so far.
    #[must_use]
    pub const fn used(&self) -> u64 {
        self.inner.used()
    }
}

pub struct ModelSystem<'a> {
    identity: IdentityLimits,
    /// Original constructor inputs for an independently scoped probability worker.
    worker_request: ModelSimulationRequest<'a>,
    /// The expansions this system shares with the request's other claims.
    shared_expansions: Option<claim_expansions::SharedExpansions>,
    /// A fully prepared native successor provider. It replaces only the
    /// successor walk; this ModelSystem remains the owner of every other
    /// subject, key, replay and retention operation.
    native_successors: std::sync::OnceLock<std::sync::Arc<dyn NativeSuccessorKernel>>,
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
    /// complete set or an index; [`TransitionSystem::initial_iter`] never
    /// builds it.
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
    /// Identity of this system as the owner of the observations it builds:
    /// only an observation this system made is lent back to a clause.
    observation_owner: std::sync::Arc<()>,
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
    /// Layout used by the existing reconstruction hook, with its original
    /// eligibility so an independently retained graph keeps its fallback.
    reconstruction_layout: std::sync::OnceLock<Option<std::sync::Arc<PackedLayout>>>,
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
    applications: BTreeMap<EffectiveId, Vec<Application<'a>>>,
    fields: BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
    populations: Vec<fsl_semantics::model::state::StatePopulation>,
    limits: ExpansionLimits,
    diagnostic_budget: Option<DiagnosticAccounting>,
    /// Finite replay only: the first kernel stop an evaluation met, behind
    /// the expansion stop or finding it becomes (FR-941).
    replay_denial: Option<std::sync::OnceLock<fsl_foundation::stop_record::StopRecord>>,
    footprints: footprints::FootprintCache,
    /// [`Self::universe_declaring`] per field, computed once.
    declaring: std::sync::Mutex<BTreeMap<DeclarationKey, Option<Vec<ObjectReference>>>>,
    /// Whether this system serves a probability item or its worker, whose
    /// expansions never read or fill the shared task-source memo.
    probability_worker: bool,
    /// The attempts' applications already computed, by observed state and
    /// attempt: see [`application::AppliedMemo`].
    applied: application::AppliedMemo,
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
    proof_integer_ranges: Arc<BTreeMap<DomainKey, IntegerInterval>>,
    /// FR-752: value-bound cuts observed while building this run's successors.
    value_bound_cuts: std::sync::Mutex<Vec<ModelBasedValueBoundCut>>,
    /// The transitions whose application was cut, in the order met, while a
    /// first-cut search is capturing them.
    cut_capture: std::sync::Mutex<Option<Vec<ModelTransition>>>,
    /// The canonical writer of this system's keys, with the identities it
    /// has already encoded.
    canonical: encode::Canonicalizer,
    transition_keys: std::sync::Mutex<TransitionKeys>,
    /// The byte bound of this system's optional result caches: one
    /// default-sized identity.
    cache: filament_exact::StorageBudget,
    symmetry_populations: symmetry::PreparedPopulations,
    #[cfg(feature = "test-support")]
    canonical_encodes: std::sync::atomic::AtomicU64,
    /// FR-185's random parameters and rewards, as FR-187 reads them.
    probabilistic: probabilistic::Tables<'a>,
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

/// A diagnostic evaluator's actual owner and first original charge denial.
struct DiagnosticAccounting {
    budget: fsl_foundation::budget::DiagnosticBudget,
    stopped: DiagnosticStopSlot,
}

type DiagnosticStopSlot =
    std::sync::Arc<std::sync::Mutex<Option<fsl_foundation::budget::DiagnosticStop>>>;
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, ModelFindingCompareFailure> {
        model_findings_equal_for_request(actual, recorded, &self.output_admission, bounds, storage)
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, ModelFindingCompareFailure> {
        model_traces_equal_for_request(actual, recorded, &self.output_admission, bounds, storage)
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
        mut self,
        budget: &fsl_foundation::budget::DiagnosticBudget,
        expansion: ExpansionLimits,
    ) -> Self {
        self.limits = expansion;
        self.probability_worker = false;
        // Optional key storage belongs to the old phase. Diagnostic key users
        // recompute instead of inheriting that allowance.
        self.transition_keys = std::sync::Mutex::new(TransitionKeys::default());
        self.diagnostic_budget = Some(DiagnosticAccounting {
            budget: budget.clone(),
            stopped: std::sync::Arc::new(std::sync::Mutex::new(None)),
        });
        self
    }

    /// Fund the actual new local holders at their ORIGINAL construction steps.
    /// The upstream admitted input/world/type tables remain original borrows;
    /// this does not census or copy that parent.
    ///
    /// # Errors
    /// The first original retained-data or cancellation refusal, before that
    /// declined step. Native Arc::new/Clone keeps its physical contract.
    #[implements("FR-226-AC-13")]
    pub(crate) fn for_diagnostics_with_budget(
        self,
        budget: &fsl_foundation::budget::DiagnosticBudget,
        expansion: ExpansionLimits,
    ) -> Result<Self, fsl_foundation::budget::BudgetStop> {
        // Fixed logical holder payload + actual first outgoing handle.
        budget.retain(256 + 8)?;
        Ok(self.for_diagnostics(budget, expansion))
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

    /// Native receiver identity text and its type-owned canonical reference.
    ///
    /// # Errors
    /// A state whose object reference cannot be reconstructed, or the stop
    /// of the row walk under `ctx`.
    pub fn invocation_receivers(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(String, filament_exact::ObjectReference)>, ExpansionFailure> {
        walk::rows_of(self, state.state(), ctx).and_then(|rows| {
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
    /// Cancellation is observed through the bounds of `ctx`.
    ///
    /// # Errors
    /// Native expansion or evaluation failure; caller stops are returned as
    /// `Stopped`, never converted to a model failure.
    pub fn visit_plan_candidates(
        &self,
        state: &ModelSimState,
        operations: &[(EffectiveId, String)],
        visitor: &mut dyn for<'event> FnMut(NativeCandidateEvent<'event>) -> NativeCandidateControl,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NativeCandidateVisit, NativeCandidateError> {
        walk::visit_plan_candidates(self, state, operations, None, visitor, ctx)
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
        visitor: &mut dyn for<'event> FnMut(NativeCandidateEvent<'event>) -> NativeCandidateControl,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NativeCandidateVisit, NativeCandidateError> {
        walk::visit_plan_candidates(self, state, operations, Some(timed_guards), visitor, ctx)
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(AdmittedTypes, SplitIdentities), AdmissionFailure> {
    let mut records = SplitIdentities::new();
    for state in initial {
        for (population, objects) in &state.state().populations {
            if !universes.contains_key(population) {
                continue;
            }
            for (key, object) in objects.iter() {
                let universe = model
                    .object_reference(&object.type_identity, key, bounds, storage)?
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
    /// Start an expansion-local native candidate counter with the exact
    /// reference bound and cancellation dispatch semantics.
    #[must_use]
    pub fn native_candidate_meter(&self) -> NativeCandidateMeter {
        NativeCandidateMeter {
            inner: walk::CandidateCount::scoped(self.limits.max_candidates, self),
        }
    }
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
    ///
    /// # Errors
    /// A broken invariant when this system has no original prepared package
    /// model or input owner; the kernel stop of the admission under `ctx`.
    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    pub(super) fn package_protocol_observation(
        &self,
        selection: &filament_checked::model::domain_package::DomainPackageRef,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<
        filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'static>,
        >,
        ExpansionFailure,
    > {
        let AdmittedModel::Package(prepared) = &self.model else {
            return Err(walk::stop(BROKEN));
        };
        let owner = self
            .input
            .package_owner()
            .ok_or_else(|| walk::stop(BROKEN))?;
        owner
            .package()
            .admit_prepared_protocol_state(
                prepared,
                selection,
                state.state(),
                state_document(),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(walk::stopped)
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
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        points.clear_invocation();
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
    ///
    /// # Errors
    /// The kernel stop of copying a range under `bounds` and `storage`.
    #[implements("FR-281-AC-22")]
    #[implements("FR-226-AC-13")]
    pub fn with_proof_bounds(
        mut self,
        proof_bounds: &[ProofBound],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        self.precheck_observation = std::sync::OnceLock::new();
        self.precheck_native_observation = std::sync::OnceLock::new();
        self.precheck_native_facts = std::sync::OnceLock::new();
        let mut ranges = BTreeMap::new();
        for proof in proof_bounds {
            if proof.kind() != Some(DomainKind::Integer) {
                continue;
            }
            let DomainKey::Node { path, .. } = proof.domain() else {
                continue;
            };
            if path.len() != 2 || path.first() != Some(&0) {
                continue;
            }
            let FiniteBound::IntegerRange(range) = proof.bound() else {
                continue;
            };
            ranges.insert(proof.domain().clone(), range.checked_copy(bounds, storage)?);
        }
        self.proof_integer_ranges = Arc::new(ranges);
        Ok(self)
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
    fn granted(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<DeclarationKey>, Stop> {
        let mut granted = BTreeSet::new();
        for declaration in self.types.object_types() {
            if self.model.type_key(declaration.key()).is_none() {
                continue;
            }
            for operation in self.operations.declared_by(declaration.key()) {
                let effect = operation.effect();
                granted.extend(effect.written_fields().cloned());
                for created in self.creatable_types(effect, bounds, storage)? {
                    if let Some(type_fields) = self.fields.get(&created) {
                        granted.extend(type_fields.iter().map(|field| field.key.clone()));
                    }
                }
            }
        }
        Ok(granted)
    }

    /// Whether FR-120's requires-bound check ([`check_model_bounds`])
    /// admits this system: every root of [`Self::domains`] is bounded.
    /// Every expansion entry point runs that check before expanding.
    ///
    /// # Errors
    /// The stop of the check under `ctx`; a stopped check is not cached.
    pub(crate) fn bounded(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, fsl_foundation::stop_record::StopRecord> {
        if let Some(bounded) = self.bounded.get() {
            return Ok(*bounded);
        }
        let bounded = match check_model_bounds(self, crate::simulation::BOUND_POSITIONS, ctx) {
            Ok(()) => true,
            Err(NotSimulated::Stopped(stop)) => return Err(stop),
            Err(_) => false,
        };
        Ok(*self.bounded.get_or_init(|| bounded))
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
        ctx: &EvalContext<'_>,
    ) -> Result<Option<domain::Domain>, ExpansionFailure> {
        self.field_domain_with_clock_selectors(type_key, field, references, None, ctx)
    }

    #[implements("FR-281-AC-22")]
    #[implements("FSpec-FR-331-AC-50")]
    fn field_domain_with_clock_selectors(
        &self,
        type_key: &DeclarationKey,
        field: &StateField,
        references: &[ObjectReference],
        selectors: Option<&domain::ClockSelectorMaxima>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<domain::Domain>, ExpansionFailure> {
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
        if !field.optional && matches!(&*field.value_type, ValueType::Integer) {
            let Some(key) = self.field_domain_key(type_key, field, ctx)? else {
                return Ok(None);
            };
            if let Some(range) = self.proof_integer_ranges.get(&key) {
                let range = range
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?;
                return self.value_domain_with_clock_selectors(
                    &ValueType::Int(range),
                    references,
                    selectors,
                    ctx,
                );
            }
        }
        self.value_domain_with_clock_selectors(&field.value_type, references, selectors, ctx)
    }

    /// The FSpec FR-331 member domain key of `field` of an object of
    /// `type_key`: its declaring type's node and `[0, ordinal]`; none when
    /// the field has no declaring attribute or ordinal.
    fn field_domain_key(
        &self,
        type_key: &DeclarationKey,
        field: &StateField,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<DomainKey>, ExpansionFailure> {
        let Some(effective_type) = self
            .types
            .object_types()
            .map(|declaration| declaration.key())
            .find(|owner| self.model.type_key(owner.clone()) == Some(type_key))
        else {
            return Ok(None);
        };
        let Some(attribute) = self
            .types
            .attributes(effective_type)
            .and_then(|attributes| {
                attributes
                    .into_iter()
                    .find(|attribute| attribute.field().name() == field.name)
            })
        else {
            return Ok(None);
        };
        let owner = attribute.owner();
        let original = owner.original();
        let node = fsl_semantics::model::key::model_node_key(
            original.package(),
            "model",
            "object_type",
            original.node(),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ExpansionFailure::from_stop)?;
        Ok(self
            .own_field_ordinal(&owner, &field.name)
            .and_then(|ordinal| u32::try_from(ordinal).ok())
            .map(|ordinal| DomainKey::Node {
                node,
                path: vec![0, ordinal],
            }))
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
    pub fn new(
        request: ModelSimulationRequest<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over(request, selections, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over_with_initial_set(request, selections, None, InitialSet::Domain, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        use fsl_semantics::model::observation::ModelSelections;

        let read = selected_model_identities(request.input.model_selections, &request.universes);
        if read.len() == request.input.model_selections.len() {
            return Self::new(request, ctx);
        }
        let sources = request.input.source_packages;
        Self::over(request, ModelSelections::new(&read, sources), None, ctx)
    }

    /// Admit a probability item's system, including reward admission before
    /// any initial-state or claim reads.
    ///
    /// # Errors
    /// Ordinary admission failures, or the kernel's own stop from a reward
    /// read admitted under `ctx`.
    #[implements("FR-921-AC-29")]
    pub fn new_probability(
        request: ModelSimulationRequest<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::probability_over(request, selections, None, InitialSet::Snapshots, ctx)
    }

    #[implements("FR-921-AC-29")]
    fn probability_over(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        other_models: Option<&StateModel>,
        initial_set: InitialSet,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let mut system =
            Self::over_without_replay(request, selections, other_models, initial_set, ctx)?;
        system.probability_worker = true;
        system.check_rewards_stopping(ctx)?;
        Ok(system)
    }

    /// Rebuild this exact original subject as an independent probability
    /// worker with its own rewards admitted under `ctx`.
    ///
    /// Original model selections, universe handling and initial-state mode
    /// are retained; evaluated states, graph rows and caches are reconstructed.
    /// Reward admission uses the same constructor as a fresh item.
    ///
    /// # Errors
    /// The original typed structural admission or the kernel's stop.
    #[implements("FR-921-AC-29")]
    pub fn probability_worker(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProbabilityAdmissionFailure> {
        let request = self.worker_request.clone();
        let other_models = self
            .worker_other_populations
            .as_ref()
            .map(|_| {
                StateModel::new(
                    request.input.model_inputs(),
                    request
                        .input
                        .types
                        .checked_copy(ctx.bounds(), ctx.builder())?,
                    request.packages,
                    request.limits.normalization,
                    ctx.bounds(),
                    ctx.builder(),
                )
            })
            .transpose()?;
        let selections = fsl_semantics::model::observation::ModelSelections::new(
            &self.worker_selections,
            request.input.source_packages,
        );
        Self::probability_over(
            request,
            selections,
            other_models.as_ref(),
            self.worker_initial_set,
            ctx,
        )
    }

    /// Admit an independent probability worker system; reward admission was
    /// already done by the owner.
    ///
    /// # Errors
    /// The structural admission failures of [`Self::new`], and the kernel
    /// stop of the admission under `ctx`.
    #[implements("FR-191-AC-8")]
    pub fn new_probability_worker(
        request: ModelSimulationRequest<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let selections = request.input.model_inputs();
        let mut system =
            Self::over_without_replay(request, selections, None, InitialSet::Snapshots, ctx)?;
        system.probability_worker = true;
        Ok(system)
    }

    /// Whether this system serves a probability item or its worker.
    #[implements("FR-191-AC-8")]
    pub(crate) fn is_probability_worker(&self) -> bool {
        self.probability_worker
    }

    /// Validate the shared structural binding of an all-probability request.
    /// Reward evaluation belongs to each item's scoped constructor, so this
    /// preflight neither evaluates rewards nor returns an executable system.
    ///
    /// # Errors
    /// The structural admission failures of [`Self::new`]. Each item must
    /// still admit its rewards through [`Self::new_with_work_scope`]; the
    /// kernel stop of the admission under `ctx`.
    pub fn validate_probability_binding(
        request: ModelSimulationRequest<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), AdmissionFailure> {
        let selections = request.input.model_inputs();
        Self::over_without_replay(request, selections, None, InitialSet::Snapshots, ctx).map(|_| ())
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
    ///
    /// # Errors
    /// The kernel stop of a conformance query under `bounds` and `storage`.
    pub fn unlisted_population_overlapping(
        &self,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&fsl_semantics::model::state::StatePopulation>, Stop> {
        let ValueType::Reference(parameter) = over else {
            return Ok(None);
        };
        let Some(initial) = self.initial_base.first() else {
            return Ok(None);
        };
        for population in &self.populations {
            if !initial.state().populations.contains_key(&population.key)
                && self.overlaps(population, parameter, bounds, storage)?
            {
                return Ok(Some(population));
            }
        }
        Ok(None)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        if request.input.model_selections.len() < 2 {
            return Self::new(request, ctx);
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
        Self::for_model_identity(request, &model, ctx)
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
        ctx: &mut EvalContext<'_>,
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
        Self::for_hyper_alias_with_models(request, clause, alias, models, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        Self::for_hyper_alias_with_models(request, clause, alias, Some(models), ctx)
    }

    #[implements("FR-173-AC-6")]
    fn for_hyper_alias_with_models(
        request: ModelSimulationRequest<'a>,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        alias: &str,
        models: Option<&BTreeMap<String, Arc<str>>>,
        ctx: &mut EvalContext<'_>,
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
            return Self::for_alias(request, alias, ctx);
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
        Self::for_model_identity(request, identity, ctx)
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
    #[implements("FR-940-AC-61", "FR-170-AC-12", "FR-1051-AC-43")]
    pub fn for_model_identity(
        request: ModelSimulationRequest<'a>,
        identity: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        if request.input.model_selections.len() > 1 {
            Self::over_model_of(request, identity, true, InitialSet::Snapshots, ctx)
        } else {
            let selections = request.input.model_inputs();
            Self::over(request, selections, None, ctx)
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
    #[implements("FR-1051-AC-43")]
    pub fn over_model(
        request: ModelSimulationRequest<'a>,
        model: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_model_of(request, model, false, InitialSet::Snapshots, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let initial = if request.initial.is_empty() {
            InitialSet::Domain
        } else {
            InitialSet::Snapshots
        };
        Self::over_model_of(request, model, false, initial, ctx)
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
        initial: InitialSet,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let selected = Self::select_model(&request, model)?;
        let sources = request.input.source_packages;
        request.input.prepare_normalized_models(
            request.packages,
            request.limits.normalization,
            ctx.bounds(),
            ctx.builder(),
        )?;
        let others = if skip_other_models {
            Some(StateModel::from_prepared_models(
                request.input.model_inputs(),
                request
                    .input
                    .types
                    .checked_copy(ctx.bounds(), ctx.builder())?,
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
            others.as_ref(),
            initial,
            ctx,
        )
    }

    fn over(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        other_models: Option<&StateModel>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        Self::over_with_initial_set(
            request,
            selections,
            other_models,
            InitialSet::Snapshots,
            ctx,
        )
    }

    fn over_with_initial_set(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        other_models: Option<&StateModel>,
        initial: InitialSet,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let system = Self::over_without_replay(request, selections, other_models, initial, ctx)?;
        system.check_rewards(ctx)?;
        Ok(system)
    }

    #[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
    #[implements("FR-921-AC-29")]
    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    #[implements("FR-226-AC-13")]
    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-255-AC-70", "FR-941-AC-16")]
    #[implements("FR-230-AC-78")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn over_without_replay(
        request: ModelSimulationRequest<'a>,
        selections: fsl_semantics::model::observation::ModelSelections<'_>,
        other_models: Option<&StateModel>,
        initial_set: InitialSet,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let mut worker_request = request.clone();
        let (worker_selections, worker_other_populations) =
            worker_selection_inputs(selections, other_models);
        let mut input = request.input;
        input.prepare_normalized_models(
            request.packages,
            request.limits.normalization,
            bounds,
            storage,
        )?;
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
                        bounds,
                        storage,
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
                        types.checked_copy(bounds, storage)?,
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
            || {
                bounds.poll().map_err(|stop| {
                    crate::automaton::PolicyStateError::NativeKey(ModelKeyError::from(stop))
                })
            },
        )
        .map_err(universe_failure)?;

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
            let (state, anchor, environment) = if snapshot_clock_shapes.is_empty() {
                match other_models {
                    Some(all_models) => model.admit_initial_scoped_with_origins(
                        all_models,
                        request.snapshots,
                        document,
                        request.limits.observation,
                        bounds,
                        storage,
                    ),
                    None => model.admit_initial_with_origins(
                        request.snapshots,
                        document,
                        request.limits.observation,
                        bounds,
                        storage,
                    ),
                }
            } else {
                model.admit_initial_with_clock_shapes(
                    other_models,
                    request.snapshots,
                    document,
                    request.limits.observation,
                    &snapshot_clock_shapes,
                    bounds,
                    storage,
                )
            }?;
            for population in universes.keys() {
                if !state.populations.contains_key(population) {
                    return Err(AdmissionFailure::Incomplete(Box::new(record(
                        Code::IncompletePopulation,
                        "incomplete-scope",
                        &[("population", population.node.clone())],
                    ))));
                }
            }
            for (population, objects) in &state.populations {
                let Some(keys) = universes.get(population) else {
                    continue;
                };
                'objects: for key in objects.keys() {
                    for held in keys {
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
                    ));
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
                    bounds,
                    storage,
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
                            return Err(fault("admitted-universe-object-type"));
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
                            ));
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
        let (admitted_types, split_identities) =
            admitted_types(&model, &universes, &initial, bounds, storage)?;

        let reference_bindings = if let Some(package) = input.source_package() {
            match ReferenceBindings::bind(
                package.checked(),
                reference_bindings::ReferenceLiteralContext {
                    model: &model,
                    types,
                    populations: &populations,
                    universes: &universes,
                    initial: &initial,
                },
                bounds,
                storage,
            ) {
                Ok(bindings) => bindings,
                // A claim over the split key refuses it before it reads a
                // literal, so a literal that cannot bind does not preempt it.
                Err(_) if !split_identities.is_empty() => ReferenceBindings::default(),
                Err(failure) => return Err(failure),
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
                .fields_shared(&type_key, bounds, storage)?
                .ok_or_else(|| fault("type-fields"))?;
            fields.insert(type_key, declared);
            applications.insert(
                identity.clone(),
                Self::applications_of(
                    input.types,
                    input.operations,
                    &model,
                    identity,
                    bounds,
                    storage,
                )?,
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
                    Some(max) if clock.presence_bit() => ValueType::collection(
                        filament_exact::CollectionType::new(
                            filament_exact::CollectionKind::Sequence,
                            ValueType::Boolean,
                            filament_exact::CardinalityBound::new((*shape).min().min(max), max)
                                .ok(),
                        ),
                        bounds,
                        storage,
                    )?,
                    Some(max) => ValueType::Int(filament_exact::IntegerInterval::construct(
                        filament_exact::Integer::from((*shape).min().min(max)),
                        filament_exact::Integer::from(max),
                        bounds,
                        storage,
                    )?),
                    None => ValueType::Integer,
                };
                let value_type = StorageBox::admitted(value_type, bounds, storage)?;
                // The owner and every object type below it holds the count.
                for (type_key, declared) in &fields {
                    let below = match model.type_identity(type_key) {
                        Some(identity) => {
                            types.conforms(&identity, clock.owner(), bounds, storage)?
                        }
                        None => false,
                    };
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
        let nested_counts =
            nested_shape::register(&input, &model, &mut fields, &mut counts, bounds, storage)
                .map_err(AdmissionFailure::from)?;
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
                    let below = match model.type_identity(type_key) {
                        Some(identity) => {
                            types.conforms(&identity, clock.owner(), bounds, storage)?
                        }
                        None => false,
                    };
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
                            value_type: StorageBox::admitted(ValueType::Boolean, bounds, storage)?,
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
            ctx,
        )
        .map_err(expansion_failure)?;
        for (type_key, field) in &bits {
            initial_stages.push(InitialStage {
                type_key: type_key.clone(),
                field: field.key.clone(),
                values: domain::Domain::Boolean,
            });
        }

        let authored_record_orders = model.record_orders(bounds, storage)?;
        let record_orders = domain::record_orders(types, &authored_record_orders, ctx)
            .map_err(expansion_failure)?;
        let clock_size_record_orders = if clock_size_places
            .iter()
            .any(clock_size::SelectedPlace::needs_snapshot_shape)
        {
            authored_record_orders
        } else {
            BTreeMap::new()
        };
        let tuple_positions = model.tuple_data_positions(bounds, storage)?;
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
        let clauses = Self::clauses_of(&input.state_clauses, bounds, storage)?;
        let probabilistic = probabilistic::Tables::of(
            input.probabilistic,
            input.source_probabilistic,
            input.read_rewards,
            bounds,
            storage,
        )?;
        let system = Self {
            identity: input.operation_identity_limits(),
            shared_expansions: None,
            native_successors: std::sync::OnceLock::new(),
            output_admission: std::sync::Mutex::new(OutputAdmission::new(output_admission_limits(
                &worker_request.limits.emit,
            ))),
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
            observation_owner: std::sync::Arc::new(()),
            precheck_native_facts: std::sync::OnceLock::new(),
            precheck_native_observation: std::sync::OnceLock::new(),
            packed_layout: std::sync::OnceLock::new(),
            reconstruction_layout: std::sync::OnceLock::new(),
            reference_bindings,
            admitted_types,
            split_identities,
            applications,
            fields,
            populations,
            limits: request.limits.expansion,
            diagnostic_budget: None,
            replay_denial: None,
            footprints: footprints::FootprintCache::default(),
            declaring: std::sync::Mutex::default(),
            probability_worker: false,
            applied: application::AppliedMemo::default(),
            key_names: encode::KeyNames::default(),
            max_value_bits: std::sync::atomic::AtomicU8::new(0),
            tester_quantities: std::sync::atomic::AtomicBool::new(false),
            proof_integer_ranges: Arc::default(),
            value_bound_cuts: std::sync::Mutex::new(Vec::new()),
            cut_capture: std::sync::Mutex::new(None),
            canonical: encode::Canonicalizer::default(),
            transition_keys: std::sync::Mutex::default(),
            cache: filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Cache,
                identity_limits().input_bytes,
            ),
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
    /// [`crate::simulation::StateKeyError`] when the key has no RFC 8785
    /// encoding under the supplied bound, or the kernel stops its encoding
    /// under `ctx`.
    #[implements("FR-262-AC-2")]
    #[implements("FR-259-AC-3")]
    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn state_key(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), crate::simulation::StateKeyError> {
        let key = self.canonical_state_key_ref_with_identity(state, identity, ctx)?;
        Ok((key.as_bytes().to_vec(), key.clone()))
    }

    /// The immutable layout derived from this system's checked populations
    /// and effective field types, when every state component has a finite
    /// scalar representation.
    ///
    /// # Errors
    /// The kernel stop of an object reference built under `ctx`; a stopped
    /// derivation is not cached.
    #[implements("FR-101-AC-21")]
    pub fn packed_layout(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<std::sync::Arc<PackedLayout>>, ExpansionFailure> {
        self.packed_layout_for(true, ctx)
    }

    /// Export the immutable finite packed layout for native compilation.
    /// Every identity slot remains fixed while runtime presence and variant
    /// are represented by separate state bits.
    #[implements("FR-1070-AC-1", "FR-1070-AC-5")]
    pub fn native_state_layout<E>(
        &self,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<NativeStateLayout>, NativeIrExportError<E>> {
        let refusal_locus = || {
            self.populations
                .first()
                .map(|population| NativeSourceLocus {
                    declaration: population.key.clone(),
                    node: NativeIrNodeIdentity::Declaration(population.key.clone()),
                    artifact_id: None,
                    coordinates: None,
                })
        };
        let Some(layout) = self.packed_layout_for_metered(true, ctx, meter)? else {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::RequiresExplicitBound,
                locus: refusal_locus().ok_or(NativeIrExportError::UnrepresentableLayout)?,
            });
        };
        let Some(mut native) = layout.native_ir_layout(meter, ctx)? else {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::ValueShape,
                locus: refusal_locus().ok_or(NativeIrExportError::UnrepresentableLayout)?,
            });
        };
        let mut field_indices = Vec::<(EffectiveId, String, u32)>::new();
        for object in &mut native.objects {
            meter().map_err(NativeIrExportError::Meter)?;
            let object_key = std::str::from_utf8(&object.identity.key)
                .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
            let Some(first_variant) = object.variants.first() else {
                return Err(NativeIrExportError::UnrepresentableLayout);
            };
            let universe_reference = self
                .model
                .object_reference(
                    &first_variant.declaration,
                    object_key,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|failure| NativeIrExportError::Admission(failure))?;
            object.identity.universe = Some(universe_reference.universe().clone());
            for variant in &mut object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                let Some(effective) = self.model.type_identity(&variant.declaration) else {
                    return Err(NativeIrExportError::Unsupported {
                        kind: NativeIrUnsupported::ValueShape,
                        locus: NativeSourceLocus {
                            declaration: variant.declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(variant.declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    });
                };
                variant.effective = Some(effective.clone());
                let Some(attributes) = self.types.attributes(effective) else {
                    return Err(NativeIrExportError::Unsupported {
                        kind: NativeIrUnsupported::ValueShape,
                        locus: NativeSourceLocus {
                            declaration: variant.declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(variant.declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    });
                };
                for field in &mut variant.fields {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let Some(attribute) = attributes
                        .iter()
                        .find(|attribute| attribute.field().name() == field.name)
                    else {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::ValueShape,
                            locus: NativeSourceLocus {
                                declaration: field.declaration.clone(),
                                node: NativeIrNodeIdentity::Declaration(field.declaration.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        });
                    };
                    let owner = attribute.owner();
                    let existing = field_indices
                        .iter()
                        .find(|(candidate, name, _)| candidate == &owner && name == &field.name)
                        .map(|(_, _, index)| *index);
                    let index = if let Some(index) = existing {
                        index
                    } else {
                        let index = u32::try_from(field_indices.len())
                            .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
                        field_indices.push((owner.clone(), field.name.clone(), index));
                        index
                    };
                    field.owner = Some(owner);
                    field.index = index;
                }
            }
        }
        let mut variant_declarations = BTreeSet::new();
        for object in &native.objects {
            for variant in &object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                variant_declarations.insert(variant.declaration.clone());
            }
        }
        for object in &mut native.objects {
            meter().map_err(NativeIrExportError::Meter)?;
            for variant in &mut object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                let Some(effective) = self.model.type_identity(&variant.declaration) else {
                    return Err(NativeIrExportError::UnrepresentableLayout);
                };
                for target_key in &variant_declarations {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let Some(target) = self.model.type_identity(target_key) else {
                        return Err(NativeIrExportError::UnrepresentableLayout);
                    };
                    if self
                        .types
                        .conforms(&effective, &target, ctx.bounds(), ctx.builder())
                        .map_err(|stop| {
                            NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                        })?
                    {
                        variant.conforms_to.push(target_key.clone());
                    }
                }
            }
        }
        Ok(Some(native))
    }

    /// Export one selected state clause directly from its checked source body
    /// or admitted package projection, preserving the first unsupported node's
    /// checked identity and expression locus.
    #[implements("FR-1070-AC-5")]
    pub(crate) fn native_state_clause<E>(
        &self,
        entry: &StateClauseEntry,
        layout: &NativeStateLayout,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<NativeClause, NativeIrExportError<E>> {
        let declaration = self
            .model
            .type_key(entry.context.clone())
            .cloned()
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        let observation = match entry.observation {
            Observation::Current => NativeObservation::Current,
            Observation::Pre => NativeObservation::Pre,
            Observation::Post => NativeObservation::Post,
        };
        let source = self
            .input
            .evaluator
            .native_state_clause_source(&entry.identity, &entry.name, ctx.bounds(), ctx.builder())
            .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::Stopped(stop)))?
            .ok_or_else(|| NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::Expression,
                locus: NativeSourceLocus {
                    declaration: declaration.clone(),
                    node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            })?;

        let mut parameters = Vec::new();
        match &source {
            native_ir::NativeClauseSource::Checked(_) => {
                let checked = self
                    .input
                    .evaluator
                    .state_clause(&entry.name)
                    .filter(|clause| clause.identity() == &entry.identity)
                    .ok_or_else(|| NativeIrExportError::Unsupported {
                        kind: NativeIrUnsupported::Expression,
                        locus: NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    })?;
                for (slot, (name, value_type)) in checked.parameters().iter().enumerate() {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let slot = u32::try_from(slot)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
                    let domain = native_domain_at(
                        value_type,
                        layout,
                        ctx,
                        NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    )?;
                    parameters.push(NativeParameter {
                        name: Some(name.clone()),
                        declaration: None,
                        slot,
                        domain,
                    });
                }
            }
            native_ir::NativeClauseSource::Package(clause) => {
                let mut declared_types = BTreeMap::<String, filament_exact::ValueType>::new();
                declared_types.insert(
                    "self".to_owned(),
                    filament_exact::ValueType::Reference(entry.context.clone()),
                );
                if let Some((declaring, operation)) = &entry.operation {
                    if let Ok(filament_checked::model::operation::OperationLookup::Declared {
                        operation: checked,
                        ..
                    }) = self.operations.resolve(
                        self.types,
                        declaring.clone(),
                        operation,
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        for (name, value_type) in checked.parameters() {
                            meter().map_err(NativeIrExportError::Meter)?;
                            let copied = value_type
                                .checked_copy(ctx.bounds(), ctx.builder())
                                .map_err(|stop| {
                                    NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                                })?;
                            declared_types.insert(name.clone(), copied);
                        }
                    }
                }
                for (name, slot) in clause.parameters() {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let value_type = declared_types.get(name).ok_or_else(|| {
                        NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Operation,
                            locus: NativeSourceLocus {
                                declaration: declaration.clone(),
                                node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        }
                    })?;
                    let slot = u32::try_from(*slot)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
                    let domain = native_domain_at(
                        value_type,
                        layout,
                        ctx,
                        NativeSourceLocus {
                            declaration: declaration.clone(),
                            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
                            artifact_id: None,
                            coordinates: None,
                        },
                    )?;
                    parameters.push(NativeParameter {
                        name: Some(name.clone()),
                        declaration: None,
                        slot,
                        domain,
                    });
                }
            }
        }

        let mut field_index = |field: &filament_semantic_value::declaration::FieldRef| {
            layout
                .objects
                .iter()
                .flat_map(|object| &object.variants)
                .flat_map(|variant| &variant.fields)
                .find(|candidate| {
                    candidate.owner.as_ref() == Some(&field.owner) && candidate.name == field.name
                })
                .map(|candidate| candidate.index)
        };
        let mut field_domain = |field: &filament_semantic_value::declaration::FieldRef| {
            layout
                .objects
                .iter()
                .flat_map(|object| &object.variants)
                .flat_map(|variant| &variant.fields)
                .find(|candidate| {
                    candidate.owner.as_ref() == Some(&field.owner) && candidate.name == field.name
                })
                .map(|candidate| candidate.domain.clone())
        };
        let mut reference_index = |object_type: &EffectiveId, key: &[u8]| {
            layout
                .references
                .iter()
                .position(|candidate| {
                    candidate.reference.object_type() == object_type
                        && candidate.reference.object().as_str().as_bytes() == key
                })
                .and_then(|index| u32::try_from(index).ok())
        };
        let mut reference_value_index = |reference: &ObjectReference| {
            layout
                .references
                .iter()
                .position(|candidate| candidate.reference == *reference)
                .and_then(|index| u32::try_from(index).ok())
        };
        let value_domain = |value_type: &filament_exact::ValueType| {
            native_ir::native_value_domain(value_type, layout, &mut |integer| {
                native_integer_bound(integer, ctx)
            })
        };
        let mut integer_ordinal = |value: &Integer, lower: &Integer, upper: &Integer| {
            if value < lower || value > upper {
                return Ok(None);
            }
            let offset = integer_arithmetic(IntegerArithmetic::Subtract(value, lower), ctx)
                .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
            Ok(offset.to_u64())
        };
        match source {
            native_ir::NativeClauseSource::Checked(body) => NativeClause::from_checked_body(
                body,
                entry.name.clone(),
                entry.identity.clone(),
                declaration,
                parameters,
                observation,
                None,
                None,
                &mut field_index,
                &mut field_domain,
                &mut reference_index,
                &mut reference_value_index,
                value_domain,
                &mut |value| native_integer_bound(value, ctx),
                &mut integer_ordinal,
                meter,
            ),
            native_ir::NativeClauseSource::Package(clause) => NativeClause::from_projection(
                clause.projection(),
                entry.name.clone(),
                entry.identity.clone(),
                declaration,
                parameters,
                observation,
                None,
                None,
                &mut field_index,
                &mut field_domain,
                &mut reference_index,
                &mut reference_value_index,
                value_domain,
                &mut |value| native_integer_bound(value, ctx),
                &mut integer_ordinal,
                meter,
            ),
        }
    }

    /// Export one checked operation, its ordered clauses, and its complete
    /// finite-universe frame description for the native transition compiler.
    #[implements("FR-1070-AC-5")]
    fn native_operation<E>(
        &self,
        application: &Application<'a>,
        layout: &NativeStateLayout,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<native_ir::NativeOperation, NativeIrExportError<E>> {
        let locus = NativeSourceLocus {
            declaration: application.key.clone(),
            node: NativeIrNodeIdentity::Declaration(application.key.clone()),
            artifact_id: None,
            coordinates: None,
        };
        if application.declaration.result().is_some() {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::OperationResult,
                locus,
            });
        }
        if (0..application.declaration.parameters().len()).any(|position| {
            self.probabilistic
                .support(application.declaring.clone(), &application.name, position)
                .is_some()
        }) {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::ProbabilisticEffect,
                locus,
            });
        }
        let receiver_variant = self
            .model
            .type_key(application.declaring.clone())
            .cloned()
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        let mut parameters = Vec::new();
        for (slot, (name, value_type)) in application.declaration.parameters().iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            // The fixed codebook contains references of the declared target
            // type. EN-1 also binds conforming subtypes, so refuse an
            // incomplete codebook before compiling the operation.
            let mut payload: &ValueType = value_type;
            while let ValueType::Option(option) = payload {
                payload = option.payload();
            }
            if let ValueType::Reference(target) = payload {
                for reference in &layout.references {
                    let actual = reference.reference.object_type();
                    meter().map_err(NativeIrExportError::Meter)?;
                    if actual != target
                        && self
                            .types
                            .conforms(actual, target, ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                            })?
                    {
                        let parameter = self
                            .model
                            .operation_by_key(&application.key)
                            .and_then(|operation| {
                                operation.parameters.iter().find(|parameter| {
                                    fsl_semantics::model::intake::member_identity_name(
                                        &application.key.node,
                                        &parameter.key.node,
                                    ) == Some(name.as_str())
                                })
                            })
                            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::ValueShape,
                            locus: NativeSourceLocus {
                                node: NativeIrNodeIdentity::Declaration(parameter.key.clone()),
                                ..locus
                            },
                        });
                    }
                }
            }
            let slot =
                u32::try_from(slot).map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
            let domain = native_domain_at(value_type, layout, ctx, locus.clone())?;
            parameters.push(NativeParameter {
                name: Some(name.clone()),
                declaration: None,
                slot,
                domain,
            });
        }

        let mut pre_entries = Vec::new();
        let mut post_entries = Vec::new();
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            if entry.operation.as_ref().is_some_and(|(declaring, name)| {
                declaring == &application.declaring && name == &application.name
            }) {
                match entry.observation {
                    Observation::Pre => pre_entries.push(entry),
                    Observation::Post => post_entries.push(entry),
                    Observation::Current => {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Operation,
                            locus: NativeSourceLocus {
                                declaration: application.key.clone(),
                                node: NativeIrNodeIdentity::Declaration(application.key.clone()),
                                artifact_id: None,
                                coordinates: None,
                            },
                        });
                    }
                }
            }
        }
        pre_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        post_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        let mut preconditions = Vec::new();
        for entry in pre_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            preconditions.push(self.native_state_clause(entry, layout, ctx, meter)?);
        }
        let mut postconditions = Vec::new();
        for entry in post_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            postconditions.push(self.native_state_clause(entry, layout, ctx, meter)?);
        }

        let frame = native_operation_frame(application, layout, meter)?;
        if frame.iter().any(|action| {
            matches!(
                action,
                native_ir::NativeFrameAction::DeleteMatchingType { .. }
            )
        }) {
            for clause in &postconditions {
                for node in &clause.nodes {
                    meter().map_err(NativeIrExportError::Meter)?;
                    if matches!(
                        node.expression,
                        native_ir::NativeExpression::Field {
                            observation: NativeObservation::Post,
                            ..
                        }
                    ) {
                        return Err(NativeIrExportError::Unsupported {
                            kind: NativeIrUnsupported::Expression,
                            locus: node.locus.clone(),
                        });
                    }
                }
            }
        }
        let mut candidate_order = Vec::new();
        for parameter in 0..parameters.len() {
            let parameter =
                u32::try_from(parameter).map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
            candidate_order.push(native_ir::NativeCandidateStep::Parameter(parameter));
        }
        for index in 0..preconditions.len() {
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Precondition,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        for (index, action) in frame.iter().enumerate() {
            if matches!(action, native_ir::NativeFrameAction::WriteField { .. }) {
                continue;
            }
            candidate_order.push(native_ir::NativeCandidateStep::Frame(
                u32::try_from(index).map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            ));
        }
        let has_field_dimensions = frame.iter().any(|action| match action {
            native_ir::NativeFrameAction::WriteField { .. } => true,
            native_ir::NativeFrameAction::Create { variants, .. } => {
                variants.iter().any(|variant| !variant.fields.is_empty())
            }
            _ => false,
        });
        if has_field_dimensions {
            candidate_order.push(native_ir::NativeCandidateStep::FieldValues);
        }
        for index in 0..postconditions.len() {
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Postcondition,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        let mut invariants = self
            .input
            .state_clauses
            .iter()
            .filter(|entry| entry.invariant)
            .collect::<Vec<_>>();
        invariants.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        for index in 0..invariants.len() {
            candidate_order.push(native_ir::NativeCandidateStep::Clause {
                phase: native_ir::NativeClausePhase::Invariant,
                index: u32::try_from(index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            });
        }
        Ok(native_ir::NativeOperation {
            declaration: application.key.clone(),
            operation_text: application.text.clone(),
            receiver_variant,
            parameters,
            preconditions,
            postconditions,
            frame,
            candidate_order,
            locus,
        })
    }

    /// Export every model invariant and operation for one complete native
    /// model profile. `None` means the identity/value layout is not finite.
    #[implements("FR-1070-AC-1", "FR-1070-AC-2", "FR-1070-AC-5")]
    pub fn native_model_ir<E>(
        &self,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<native_ir::NativeModelIr>, NativeIrExportError<E>> {
        // Check the caller's preparation/cancellation meter before asking the
        // ordinary model path to materialize its packed projection. This is
        // the first potentially allocating step in complete-profile export.
        meter().map_err(NativeIrExportError::Meter)?;
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            if !entry.invariant && entry.operation.is_none() {
                let declaration = self
                    .model
                    .type_key(entry.context.clone())
                    .cloned()
                    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::ConstraintClause,
                    locus: NativeSourceLocus {
                        declaration,
                        node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                        artifact_id: None,
                        coordinates: None,
                    },
                });
            }
        }
        let Some(layout) = self.native_state_layout(ctx, meter)? else {
            return Ok(None);
        };

        let mut invariant_entries = Vec::new();
        for entry in &self.input.state_clauses {
            meter().map_err(NativeIrExportError::Meter)?;
            if entry.invariant {
                invariant_entries.push(entry);
            }
        }
        invariant_entries.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
        let mut invariants = Vec::new();
        for entry in invariant_entries {
            meter().map_err(NativeIrExportError::Meter)?;
            invariants.push(self.native_state_clause(entry, &layout, ctx, meter)?);
        }

        let mut operations = Vec::new();
        for application in self.applications.values().flatten() {
            meter().map_err(NativeIrExportError::Meter)?;
            operations.push(application);
        }
        operations.sort_by(|left, right| {
            (left.declaring.clone(), left.name.as_bytes())
                .cmp(&(right.declaring.clone(), right.name.as_bytes()))
        });
        operations
            .dedup_by(|next, kept| next.declaring == kept.declaring && next.name == kept.name);
        let mut native_operations = Vec::new();
        for application in operations {
            meter().map_err(NativeIrExportError::Meter)?;
            native_operations.push(self.native_operation(application, &layout, ctx, meter)?);
        }

        Ok(Some(native_ir::NativeModelIr {
            layout,
            initial: native_ir::NativeInitialStates::ReferenceGenerator,
            operations: native_operations,
            invariants,
        }))
    }

    /// Build the exact FR-181 transition identity for an already enumerated
    /// native operation binding, without invoking the transition walker.
    pub fn native_transition_for_candidate(
        &self,
        operation: &native_ir::NativeOperation,
        layout: &NativeStateLayout,
        receiver: u32,
        encoded_arguments: &[u128],
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelTransition, Vec<Value>), ExpansionFailure> {
        let application = self
            .applications
            .values()
            .flatten()
            .find(|application| application.key == operation.declaration)
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        if encoded_arguments.len() != operation.parameters.len() {
            return Err(ExpansionFailure::fault(BROKEN));
        }
        let receiver_object = layout
            .objects
            .get(usize::try_from(receiver).map_err(|_| ExpansionFailure::fault(BROKEN))?)
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let receiver_variant = receiver_object
            .variants
            .iter()
            .find(|variant| variant.declaration == operation.receiver_variant)
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let receiver_reference = layout
            .references
            .iter()
            .find(|reference| {
                receiver_object.contains_reference(reference)
                    && receiver_variant.effective.as_ref()
                        == Some(reference.reference.object_type())
            })
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let receiver_text = encode::reference_enc(&receiver_reference.reference)
            .canonical_text(frames::text_limits())
            .map_err(|_| ExpansionFailure::fault(BROKEN))?;

        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(operation.parameters.len())
            .map_err(|_| {
                ExpansionFailure::allocation(
                    operation
                        .parameters
                        .len()
                        .saturating_mul(std::mem::size_of::<Value>()),
                )
            })?;
        for ((_, value_type), ordinal) in application
            .declaration
            .parameters()
            .iter()
            .zip(encoded_arguments)
        {
            arguments.push(native_value_from_ordinal(
                value_type,
                &operation.parameters[arguments.len()].domain,
                *ordinal,
                ctx,
            )?);
        }
        let argument_texts = arguments
            .iter()
            .map(|value| frames::text_of(value, self.typing()))
            .collect::<Result<Vec<_>, _>>()?;
        let transition = ModelTransition::new(
            application.text.clone(),
            Some(receiver_text),
            argument_texts,
            frames::text_limits(),
        )
        .map_err(|_| ExpansionFailure::fault(BROKEN))?;
        Ok((transition, arguments))
    }

    /// Install the one completely prepared successor provider for this EN-1
    /// run. A second install is an internal route error; after installation,
    /// provider failures are returned directly and never fall back to the
    /// reference interpreter.
    #[implements("FR-1070-AC-9")]
    pub fn install_native_successors(
        &self,
        kernel: std::sync::Arc<dyn NativeSuccessorKernel>,
    ) -> Result<(), std::sync::Arc<dyn NativeSuccessorKernel>> {
        self.native_successors.set(kernel)
    }

    /// The already-installed native provider's optional prepared-phase
    /// verifier, if it supports bounded postcondition checks.
    #[must_use]
    pub fn native_candidate_phase_verifier(
        &self,
    ) -> Option<&dyn native_ir::NativeCandidatePhaseVerifier> {
        self.native_successors
            .get()
            .and_then(|kernel| kernel.candidate_phase_verifier())
    }

    /// Visit bounded pages over caller-owned packed parents. Each row's parent
    /// and row ordinals identify it across pages and parent partitions. The
    /// callback runs before preparing or charging the next page.
    #[implements("FR-1070-AC-1")]
    pub fn native_visit_postcondition_range(
        &self,
        parents: &native_ir::NativeParentRange,
        range: native_ir::NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
        visit: &mut native_ir::NativePostconditionVisitor<'_>,
    ) -> Option<Result<(), native_ir::NativeCandidatePhaseStop>> {
        self.native_successors
            .get()
            .and_then(|kernel| kernel.visit_postcondition_range(self, parents, range, ctx, visit))
    }

    /// Materialize one fully evaluated native candidate. This path only
    /// decodes the generated packed state and reconstructs FR-120 result data;
    /// it never calls the reference transition interpreter.
    #[implements("FR-1070-AC-8", "FR-226-AC-9", "FR-226-AC-13")]
    pub fn native_materialize_candidate(
        &self,
        predecessor: &ModelSimState,
        layout: &NativeStateLayout,
        result: native_ir::NativeCandidateResult,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(ModelTransition, ModelSimState), ExpansionFailure> {
        let packed_layout = self
            .packed_layout(ctx)?
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let packed = PackedModelState::from_native_bytes(result.post_state);
        let candidate = packed_layout
            .unpack(&packed, ctx.bounds(), ctx.builder())?
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;

        let identity =
            |ordinal: u32| -> Result<&native_ir::NativeObjectIdentity, ExpansionFailure> {
                layout
                    .objects
                    .get(usize::try_from(ordinal).map_err(|_| ExpansionFailure::fault(BROKEN))?)
                    .map(|object| &object.identity)
                    .ok_or_else(|| ExpansionFailure::fault(BROKEN))
            };
        let decode_key = |ordinal: u32| -> Result<
            (filament_checked::key::DeclarationKey, String),
            ExpansionFailure,
        > {
            let object = identity(ordinal)?;
            let key = String::from_utf8(object.key.clone())
                .map_err(|_| ExpansionFailure::fault(BROKEN))?;
            Ok((object.population.clone(), key))
        };
        let created = result
            .created
            .iter()
            .map(|ordinal| decode_key(*ordinal))
            .collect::<Result<Vec<_>, _>>()?;
        let deleted = result
            .deleted
            .iter()
            .map(|ordinal| decode_key(*ordinal))
            .collect::<Result<Vec<_>, _>>()?;
        let mut effect = self.native_effect_for_candidate(
            predecessor.state(),
            &candidate,
            &created,
            &deleted,
            ctx,
        )?;
        effect.result = result
            .result
            .as_ref()
            .map(|value| frames::text_of(value, self.typing()))
            .transpose()?;

        let reached = if !result.writes.is_empty() {
            if let Some((indices, _)) = predecessor.origin_custody() {
                let mut writes = Vec::new();
                writes.try_reserve_exact(result.writes.len()).map_err(|_| {
                    ExpansionFailure::allocation(result.writes.len().saturating_mul(
                        std::mem::size_of::<(
                            filament_checked::key::DeclarationKey,
                            String,
                            fsl_semantics::model::state::StateField,
                        )>(),
                    ))
                })?;
                for write in &result.writes {
                    let identity = identity(write.object)?;
                    let key = String::from_utf8(identity.key.clone())
                        .map_err(|_| ExpansionFailure::fault(BROKEN))?;
                    let object = candidate
                        .populations
                        .get(&identity.population)
                        .and_then(|objects| objects.get(key.as_str()))
                        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
                    let variant = layout.objects[write.object as usize]
                        .variants
                        .iter()
                        .find(|variant| variant.declaration == object.type_identity)
                        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
                    let declaration = variant
                        .fields
                        .iter()
                        .find(|field| field.index == write.field)
                        .map(|field| &field.declaration)
                        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
                    let field = self
                        .fields
                        .get(&object.type_identity)
                        .and_then(|fields| fields.iter().find(|field| &field.key == declaration))
                        .cloned()
                        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
                    writes.push((identity.population.clone(), key, field));
                }
                let empty_origins =
                    fsl_semantics::model::object_environment::ReferenceOrigins::default();
                let rows = self
                    .model
                    .field_origin_rows_with_budget(
                        indices,
                        writes.iter().map(|(population, key, field)| {
                            (population, key.as_str(), field, &empty_origins)
                        }),
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(frames::preparation_stop)?;
                let delta = indices
                    .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
                    .map_err(frames::preparation_stop)?;
                predecessor.reached_with_origins(
                    candidate,
                    handler_anchor(&result.operation_text),
                    effect,
                    delta,
                )
            } else {
                predecessor.reached(candidate, handler_anchor(&result.operation_text), effect)
            }
        } else {
            predecessor.reached(candidate, handler_anchor(&result.operation_text), effect)
        };
        Ok((result.transition, reached))
    }

    /// Convert the native kernel's already evaluated invariant outcomes into
    /// FR-120 findings in the kernel's checked clause/reference order.
    #[implements("FR-1070-AC-8", "FR-120-AC-5")]
    pub fn native_materialize_invariant_findings(
        &self,
        predecessor: &ModelSimState,
        layout: &NativeStateLayout,
        clauses: &[NativeClause],
        outcomes: &[native_ir::NativeInvariantOutcome],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        let mut findings = Vec::new();
        for outcome in outcomes {
            if !outcome.violated {
                continue;
            }
            let clause = clauses
                .get(
                    usize::try_from(outcome.invariant)
                        .map_err(|_| ExpansionFailure::fault(BROKEN))?,
                )
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            let object = outcome
                .object
                .and_then(|ordinal| layout.objects.get(ordinal as usize))
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            let key = std::str::from_utf8(&object.identity.key)
                .map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let state_object = predecessor
                .state()
                .populations
                .get(&object.identity.population)
                .and_then(|population| population.get(key))
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            let self_object = self
                .model
                .object_reference(
                    &state_object.type_identity,
                    key,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(native_admission_stop)?;
            findings.push(ModelFinding::InvariantViolated {
                clause: clause.name.clone(),
                self_object,
                anchor: predecessor.required_anchor()?.clone(),
            });
        }
        Ok(findings)
    }

    fn packed_layout_for(
        &self,
        binary64: bool,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<std::sync::Arc<PackedLayout>>, ExpansionFailure> {
        let cache = if binary64 {
            &self.packed_layout
        } else {
            &self.reconstruction_layout
        };
        if let Some(layout) = cache.get() {
            return Ok(layout.clone());
        }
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
                    let reference = match self.model.object_reference(
                        type_key,
                        object,
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        Ok(reference) => reference,
                        Err(AdmissionFailure::Stopped(stop)) => {
                            return Err(ExpansionFailure::from_stop(stop));
                        }
                        Err(AdmissionFailure::Recorded(record)) => {
                            return Err(ExpansionFailure::Stopped(record));
                        }
                        Err(_) => continue,
                    };
                    if !values.contains(&reference) {
                        values.push(reference);
                    }
                }
            }
        }
        let layout = PackedLayout::new(
            &self.populations,
            &self.universes,
            &self.fields,
            &references,
            binary64,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ExpansionFailure::from_stop)?
        .map(std::sync::Arc::new);
        Ok(cache.get_or_init(|| layout).clone())
    }

    fn packed_layout_for_metered<E>(
        &self,
        binary64: bool,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<std::sync::Arc<PackedLayout>>, NativeIrExportError<E>> {
        let cache = if binary64 {
            &self.packed_layout
        } else {
            &self.reconstruction_layout
        };
        let mut references = BTreeMap::<EffectiveId, Vec<ObjectReference>>::new();
        for population in &self.populations {
            meter().map_err(NativeIrExportError::Meter)?;
            let Some(objects) = self.universes.get(&population.key) else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::RequiresExplicitBound,
                    locus: NativeSourceLocus {
                        declaration: population.key.clone(),
                        node: NativeIrNodeIdentity::Declaration(population.key.clone()),
                        artifact_id: None,
                        coordinates: None,
                    },
                });
            };
            for type_key in &population.member_types {
                meter().map_err(NativeIrExportError::Meter)?;
                let Some(target) = self.model.type_identity(type_key) else {
                    continue;
                };
                let values = references.entry(target).or_default();
                for object in objects {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let reference = match self.model.object_reference(
                        type_key,
                        object,
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        Ok(reference) => reference,
                        Err(AdmissionFailure::Stopped(stop)) => {
                            return Err(NativeIrExportError::Model(ExpansionFailure::from_stop(
                                stop,
                            )));
                        }
                        Err(AdmissionFailure::Recorded(record)) => {
                            return Err(NativeIrExportError::Model(ExpansionFailure::Stopped(
                                record,
                            )));
                        }
                        Err(failure) => return Err(NativeIrExportError::Admission(failure)),
                    };
                    if !values.contains(&reference) {
                        values.push(reference);
                    }
                }
            }
        }
        // Classify every checked field domain before asking the packed layout
        // builder to retain its rows. This preserves a typed family and field
        // locus for finite-layout refusals such as unbounded scalars, text,
        // and references without a finite identity universe.
        let mut domain_layout = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: 0,
        };
        for values in references.values() {
            for reference in values {
                meter().map_err(NativeIrExportError::Meter)?;
                domain_layout.references.push(NativeReferenceIdentity {
                    reference: reference.clone(),
                });
            }
        }
        for population in &self.populations {
            meter().map_err(NativeIrExportError::Meter)?;
            for type_key in &population.member_types {
                meter().map_err(NativeIrExportError::Meter)?;
                let Some(fields) = self.fields.get(type_key) else {
                    continue;
                };
                for field in fields.iter() {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let locus = NativeSourceLocus {
                        declaration: field.key.clone(),
                        node: NativeIrNodeIdentity::Declaration(field.key.clone()),
                        artifact_id: None,
                        coordinates: None,
                    };
                    match native_ir::native_value_domain(
                        &field.value_type,
                        &domain_layout,
                        &mut |integer| native_integer_bound(integer, ctx),
                    ) {
                        Ok(_) => {}
                        Err(native_ir::NativeDomainFailure::Unsupported(kind)) => {
                            return Err(NativeIrExportError::Unsupported { kind, locus });
                        }
                        Err(native_ir::NativeDomainFailure::Export(error)) => return Err(error),
                    }
                }
            }
        }
        // Native refusal classification must precede this cache read. The
        // reference path may have cached `None` for a non-finite field before
        // native preparation was requested; returning that cache entry here
        // would lose the checked field/population locus that explains it.
        if let Some(layout) = cache.get() {
            return Ok(layout.clone());
        }
        let layout = PackedLayout::new_metered(
            &self.populations,
            &self.universes,
            &self.fields,
            &references,
            binary64,
            ctx.bounds(),
            ctx.builder(),
            meter,
        )
        .map_err(|error| match error {
            packed::PackedLayoutBuildError::Meter(error) => NativeIrExportError::Meter(error),
            packed::PackedLayoutBuildError::Model(stop) => {
                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
            }
        })?;
        let Some(layout) = layout else {
            let declaration = self
                .populations
                .first()
                .map(|population| population.key.clone())
                .ok_or(NativeIrExportError::UnrepresentableLayout)?;
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::ValueShape,
                locus: NativeSourceLocus {
                    declaration: declaration.clone(),
                    node: NativeIrNodeIdentity::Declaration(declaration),
                    artifact_id: None,
                    coordinates: None,
                },
            });
        };
        let layout = Some(std::sync::Arc::new(layout));
        Ok(cache.get_or_init(|| layout).clone())
    }

    /// Pack `state` under the system's checked finite layout.
    ///
    /// # Errors
    /// The kernel stop of deriving the layout under `ctx`.
    #[implements("FR-101-AC-21")]
    pub fn pack_state(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<PackedModelState>, ExpansionFailure> {
        match self.packed_layout(ctx)? {
            Some(layout) => layout
                .pack(state.state(), ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop),
            None => Ok(None),
        }
    }

    /// Reconstruct the canonical RFC 8785 state key from a packed state.
    ///
    /// # Errors
    /// The kernel stop of deriving the layout under `ctx`.
    #[implements("FR-101-AC-21")]
    pub fn packed_state_key(
        &self,
        packed: &PackedModelState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<crate::simulation::StateKey>, ModelKeyExpansionError> {
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        let Some(state) = layout
            .unpack(packed, ctx.bounds(), ctx.builder())
            .map_err(ModelKeyExpansionError::from)?
        else {
            return Ok(None);
        };
        self.encode_state_key(&state, identity_limits(), ctx)
            .map(Some)
            .map_err(|error| match error {
                crate::simulation::StateKeyError::Stopped(stop) => {
                    ModelKeyExpansionError::from(ExpansionFailure::Stopped(stop))
                }
                crate::simulation::StateKeyError::Encoding(refusal) => {
                    ModelKeyError::Encoding(refusal).into()
                }
                crate::simulation::StateKeyError::NotAStop(stop) => {
                    ModelKeyError::KernelFailure(stop).into()
                }
            })
    }

    /// Write FR-101 state order bytes directly from a row emitted by this
    /// system's admitted native provider. The bounded identity writer reads
    /// one field at a time without constructing a simulation state.
    #[implements("FR-101-AC-2", "FR-1070-AC-1")]
    pub fn native_packed_order_key(
        &self,
        row: &[u8],
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, ModelKeyExpansionError> {
        let layout = self
            .packed_layout(ctx)?
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let bytes = encode::bounded::native_packed_bytes(
            &self.model,
            self.typing(),
            &layout,
            row,
            identity,
            ctx,
        )?;
        Ok(crate::simulation::StateKey::from_canonical_bytes(bytes))
    }

    /// Restore a successor row emitted by this system's native provider,
    /// attaching the caller-retained provenance without routing through the
    /// reference transition walker.
    #[implements("FR-101-AC-21", "FR-1070-AC-1")]
    pub fn restore_native_packed_state(
        &self,
        bytes: Vec<u8>,
        provenance: ModelStateProvenance,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ExpansionFailure> {
        let layout = self
            .packed_layout(ctx)?
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let packed = PackedModelState::from_native_bytes(bytes);
        let state = layout
            .unpack(&packed, ctx.bounds(), ctx.builder())?
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        Ok(ModelSimState::from_packed_parts(state, provenance))
    }

    /// The canonical key of a raw model state, its projection bounded by
    /// `ctx` and its bytes by `identity`.
    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn encode_state_key(
        &self,
        state: &fsl_semantics::model::state::ModelState,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, crate::simulation::StateKeyError> {
        #[cfg(feature = "test-support")]
        self.canonical_encodes
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(feature = "engine-probe")]
        self.record_work(probe::ModelWorkEvent::RawStateEncode, 1);
        let bytes = encode::bounded::model_bytes(&self.model, state, self.typing(), identity, ctx)
            .map_err(|error| encode::state_key_error(error, identity))?;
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
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ModelKeyError> {
        clone_state_in(state, identity, ctx)
    }

    /// [`Self::clone_state_with_budget`] under the caller's bounds and a
    /// handle on its builder storage, for a caller whose context is lent to
    /// a running walk.
    ///
    /// # Errors
    /// Original storage, work, integer representation and cancellation refusals.
    pub fn clone_state_within(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ModelSimState, ModelKeyError> {
        clone_state_in(
            state,
            identity,
            &key_budget::KeyBounds::new(bounds, storage),
        )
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
        ctx: &EvalContext<'_>,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), ModelKeyError> {
        encode::write_value_into(value, self.typing(), identity, ctx, writer)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ObjectReference>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope::new(identity, ctx);
        let result = (|| {
            // Labels are compared against complete original declaration text;
            // no segment splitting or suffix matching creates a binding.
            let mut selected = None;
            let mut populations = self.populations.iter();
            loop {
                scope.poll()?;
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
            // All three components originate in original admitted metadata;
            // the object text is copied under the route's bounds and storage.
            let object = filament_exact::ObjectId::construct(
                actual_key.to_owned(),
                scope.bounds(),
                scope.storage(),
            )
            .map_err(|stop| scope.fail(ModelKeyError::from(stop)))?;
            ObjectReference::construct(
                universe.clone(),
                actual.clone(),
                object,
                scope.bounds(),
                scope.storage(),
            )
            .map(Some)
            .map_err(|stop| scope.fail(ModelKeyError::from(stop)))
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
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope::new(identity, ctx);
        let result = (|| {
            let mut populations = self.populations.iter();
            loop {
                scope.poll()?;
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
                        scope.poll()?;
                        Ok(universe == reference.universe() && actual == reference.object_type())
                    },
                )?;
                if held.is_some() {
                    return Ok(true);
                }
            }
        })();
        scope.finish_key(result)
    }

    #[implements("FR-895-AC-56", "FR-895-AC-57", "FR-896-AC-12")]
    fn recording_population_key<'m>(
        &'m self,
        selected: &fsl_semantics::model::state::StatePopulation,
        key: &str,
        scope: &key_budget::KeyScope<'_>,
    ) -> Result<Option<&'m str>, crate::simulation::ExpansionFailure> {
        use key_budget::KeyPolicy;
        let mut members = None;
        let mut universes = self.universes.iter();
        loop {
            scope.poll()?;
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
            scope.poll()?;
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
        ) -> Result<bool, crate::simulation::ExpansionFailure>,
    ) -> Result<Option<(&'m UniverseId, &'m EffectiveId)>, crate::simulation::ExpansionFailure>
    {
        use key_budget::KeyPolicy;
        let conforms = |actual: &EffectiveId, expected: &EffectiveId| {
            self.types
                .conforms(actual, expected, scope.bounds(), scope.storage())
                .map_err(|stop| scope.fail(ModelKeyError::from(stop)))
        };
        let mut covered =
            |actual_type: &DeclarationKey,
             universe: &UniverseId|
             -> Result<Option<&EffectiveId>, crate::simulation::ExpansionFailure> {
                let Some(actual) = self
                    .model
                    .type_identity_with_work(actual_type, &mut |_| scope.poll())?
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
                    scope.poll()?;
                    let Some(member_type) = member_types.next() else {
                        return Ok(None);
                    };
                    let Some(member_type) = self
                        .model
                        .type_identity_with_work(member_type, &mut |_| scope.poll())?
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
            scope.poll()?;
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
            scope.poll()?;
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
                scope.poll()?;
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
        ctx: &EvalContext<'_>,
    ) -> Result<filament_semantic_value::model_transition::ModelTransition, ModelKeyError> {
        clone_transition_in(transition, identity, ctx)
    }

    /// [`Self::clone_transition_with_budget`] under the caller's bounds and a
    /// handle on its builder storage, for a caller whose context is lent to
    /// a running walk.
    ///
    /// # Errors
    /// Original caller storage, work and cancellation refusals.
    pub fn clone_transition_within(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_semantic_value::model_transition::ModelTransition, ModelKeyError> {
        clone_transition_in(
            transition,
            identity,
            &key_budget::KeyBounds::new(bounds, storage),
        )
    }

    /// Start an invocation-local encoder for immutable native key fragments.
    /// The caller lends the same original budget/cancellation on every encode.
    /// # Errors
    /// Original caller work or cancellation denial during construction.
    #[implements("FR-120-AC-42")]
    pub fn state_key_encoder<'s>(
        &'s self,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelKeyEncoder<'s, 'a>, ModelKeyError> {
        ModelKeyEncoder::new(self, identity, ctx)
    }

    /// Canonical raw model identity bytes under the context's builder budget.
    ///
    /// `identity` bounds raw identity bytes, independently of any certificate
    /// transport limit. The context's builder budget and cancellation are
    /// shared across calls; this method makes no duplicate state-key buffer.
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        #[cfg(feature = "engine-probe")]
        self.record_work(probe::ModelWorkEvent::BudgetedStateEncode, 1);
        encode::bounded::model_bytes(&self.model, state.state(), self.typing(), identity, ctx)
    }

    /// Stage a canonical key using a worker's reserved scratch. The caller
    /// keeps the route context and decides whether to accept this result or
    /// run the authoritative key walk in order.
    #[implements("FR-167-AC-8")]
    pub fn stage_state_key(
        &self,
        state: &ModelSimState,
        bounds: &Bounds,
        scratch: &StorageBudget,
    ) -> Result<crate::simulation::StateKey, ModelKeyError> {
        let bytes = encode::bounded::model_bytes(
            &self.model,
            state.state(),
            self.typing(),
            self.identity_limits(),
            &key_budget::KeyBounds::new(bounds, scratch),
        )?;
        Ok(crate::simulation::StateKey::from_canonical_bytes(bytes))
    }

    /// The full canonical state key used by the FR-101 simulator.
    pub(crate) fn canonical_state_key(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, crate::simulation::StateKeyError> {
        self.canonical_state_key_ref(state, ctx).cloned()
    }

    #[implements("FR-101-AC-2")]
    pub(crate) fn canonical_state_key_ref<'s>(
        &self,
        state: &'s ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<&'s crate::simulation::StateKey, crate::simulation::StateKeyError> {
        self.canonical_state_key_ref_with_identity(state, self.identity_limits(), ctx)
    }

    /// Borrow the state's one complete canonical key under this caller allowance.
    /// Failed cold encodes never publish a memo, and warm reads recheck the bound.
    /// A kernel stop of the encoding under `ctx` is returned as it arose.
    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-101-AC-2")]
    pub(crate) fn canonical_state_key_ref_with_identity<'s>(
        &self,
        state: &'s ModelSimState,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<&'s crate::simulation::StateKey, crate::simulation::StateKeyError> {
        let key = state.memoized_key(|state| self.encode_state_key(state, identity, ctx))?;
        let actual = u128::try_from(key.as_bytes().len()).unwrap_or(u128::MAX);
        if actual > u128::from(identity.input_bytes) {
            // Re-admit through the writer so a warm refusal reports the same
            // first denied write as a cold encode under this allowance.
            return self
                .encode_state_key(state.state(), identity, ctx)
                .map(|_| key);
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

    /// Bytes this run's optional model-result caches hold.
    #[cfg(feature = "test-support")]
    pub fn optional_result_retention_units(&self) -> u64 {
        self.cache.live()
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
        // Memo admission has its own byte bound: exhausting it recomputes a key
        // rather than stopping the caller. It retains no more than one
        // default-sized identity.
        if self.retain_model_result(&mut keys, units) {
            keys.entries.insert(transition.clone(), bytes.clone());
        }
        Ok(bytes)
    }

    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-13")]
    fn retain_model_result(&self, keys: &mut TransitionKeys, units: u64) -> bool {
        if self.diagnostic_budget.is_some() {
            return false;
        }
        let Ok(lease) = self.cache.reserve(units) else {
            return false;
        };
        match &mut keys.retained {
            Some(held) => held.merge(lease).is_ok(),
            retained @ None => {
                *retained = Some(lease);
                true
            }
        }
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
        self.cache.bound().saturating_sub(self.cache.live())
    }

    /// Publish an optional source key only after the owning retention ledger
    /// admits its new shared storage. An encoding refusal or a declined
    /// retention leaves the memo empty (`None`); a kernel stop of the encoding
    /// under `ctx` is returned.
    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-13")]
    fn optional_source_key<'s>(
        &self,
        state: &'s ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<(&'s crate::simulation::StateKey, u64)>, StopRecord> {
        enum Declined {
            Refused,
            Stopped(StopRecord),
        }
        if self.diagnostic_budget.is_some() {
            return Ok(None);
        }
        let admitted = std::cell::Cell::new(0_u64);
        let key = state.memoized_key(|state| {
            let overhead = u64::try_from(
                size_of::<crate::simulation::StateKey>()
                    + 4 * size_of::<usize>()
                    // Arc<[u8]>'s allocation layout pads its tail to the
                    // atomic reference counts' alignment.
                    + std::mem::align_of::<std::sync::atomic::AtomicUsize>()
                    - 1,
            )
            .map_err(|_| Declined::Refused)?;
            let room = self
                .model_result_room()
                .checked_sub(overhead)
                .ok_or(Declined::Refused)?;
            let key = self
                .encode_state_key(state, identity_limits().with_input_bytes(room), ctx)
                .map_err(|error| match error {
                    crate::simulation::StateKeyError::Stopped(stop) => Declined::Stopped(stop),
                    crate::simulation::StateKeyError::Encoding(_) => Declined::Refused,
                    crate::simulation::StateKeyError::NotAStop(_) => Declined::Refused,
                })?;
            let units = u64::try_from(key.as_bytes().len())
                .map_err(|_| Declined::Refused)?
                .checked_add(overhead)
                .ok_or(Declined::Refused)?;
            if !self.try_retain_model_result(units) {
                return Err(Declined::Refused);
            }
            admitted.set(units);
            Ok(key)
        });
        match key {
            Ok(key) => Ok(Some((key, admitted.get()))),
            Err(Declined::Refused) => Ok(None),
            Err(Declined::Stopped(stop)) => Err(stop),
        }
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<ModelRelationTransition, ModelSimState, ModelFinding>, ExpansionFailure>
    {
        let expanded = walk::expand_relation_state(self, state, ctx)?;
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
    /// An [`ExpansionFailure`] when the identity has no canonical encoding.
    pub fn scheduled_identity_key(
        &self,
        identity: &ScheduledIdentity,
    ) -> Result<Vec<u8>, ExpansionFailure> {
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_bytes(scheduled, random, self.typing(), identity, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_transition_bytes(scheduled, random, self.typing(), identity, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::scheduled_transition_bytes(scheduled, identity, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        encode::bounded::pending_schedule_bytes(schedule, random, self.typing(), identity, ctx)
    }

    /// The object a transition applies to, when it names one, its identities
    /// admitted under `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel stop that ended admitting the receiver's identities.
    pub fn transition_receiver(
        transition: &ModelTransition,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ObjectReference>, Stop> {
        match transition.receiver() {
            Some(text) => encode::parse_reference(text, bounds, storage),
            None => Ok(None),
        }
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
    /// The identity owner's encoding failure, or the stop of `ctx`'s bounds.
    pub fn schedule_value(
        &self,
        scheduled: &ScheduledIdentity,
        ctx: &EvalContext<'_>,
    ) -> Result<serde_json::Value, ModelKeyError> {
        let bytes = encode::bounded::pending_bytes(
            scheduled,
            &[],
            self.typing(),
            IdentityLimits::default(),
            ctx,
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
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&str>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope::new(identity, ctx);
        let result = (|| {
            let mut applications = self.applications.values().flatten();
            loop {
                scope.poll()?;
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(EffectiveId, &str, &str)>, ModelKeyError> {
        use key_budget::KeyPolicy;
        let scope = key_budget::KeyScope::new(identity, ctx);
        let result = (|| {
            let mut operations = Vec::new();
            let mut applications = self.applications.values().flatten();
            loop {
                scope.poll()?;
                let Some(application) = applications.next() else {
                    break;
                };
                key_budget::reserve(Some(&scope), &mut operations, 1)?;
                // The identity shares its admitted owner chain; no bytes are copied.
                let declaring = application.declaring.clone();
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
                scope.poll()?;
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
    ) -> Result<std::cmp::Ordering, crate::simulation::ExpansionFailure> {
        let mut left = left.owner_chain().iter();
        let mut right = right.owner_chain().iter();
        loop {
            policy.poll()?;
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
    /// An [`ExpansionFailure`] when the state cannot be walked or the identities
    /// exceed the candidate bound, or the stop of the walk under `ctx`.
    pub fn transition_identities(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        walk::identities_of(self, state, ctx)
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
        operations: &'a filament_checked::model::operation::OperationTable,
        model: &StateModel,
        identity: EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<Application<'a>>, AdmissionFailure> {
        let mut names = BTreeSet::new();
        for declaring in types.object_types() {
            if types.conforms(&identity, &declaring.key(), bounds, storage)? {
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
            } = operations.resolve(types, identity.clone(), &name, bounds, storage)?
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
                declaration: operation,
                text,
            });
        }
        Ok(applications)
    }

    /// The package's state clauses by kind, each kind in ascending name order.
    #[implements("FR-893-AC-6")]
    fn clauses_of(
        entries: &[StateClauseEntry],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Clauses, AdmissionFailure> {
        let mut clauses = Clauses::default();
        let mut precondition_ids = BTreeSet::new();
        for clause in entries {
            let info = ClauseInfo {
                name: clause.name.clone(),
                qualified: QualifiedName::unqualified(&clause.name, bounds, storage).map_err(
                    |error| match error {
                        fsl_foundation::qualified_name::QualifiedNameError::Stopped(stop) => {
                            AdmissionFailure::from(stop)
                        }
                        fsl_foundation::qualified_name::QualifiedNameError::Invalid(_) => {
                            fault("clause-name")
                        }
                    },
                )?,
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
    ///
    /// # Errors
    /// The kernel stop of a key, type copy or domain expansion under `ctx`.
    pub fn domains(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(NodeKey, ValueType)>, ModelKeyExpansionError> {
        Ok(self
            .rooted_domains(ctx)?
            .into_iter()
            .map(|(node, _, value_type)| (node, value_type))
            .collect())
    }

    /// Whether the current native evaluator can enumerate a numeric result
    /// type with its active bounds. Source planning uses this capability
    /// before search rather than treating a missing domain as no outcomes.
    pub fn has_native_result_domain(
        &self,
        value_type: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        self.value_domain(value_type, &[], ctx)
            .map(|domain| domain.is_some())
    }

    /// The finite result constants proved by one operation's checked
    /// postconditions, if an authored top-level conjunct equates `result`
    /// with one typed constant or a finite disjunction of them.
    ///
    /// # Errors
    /// The stop of copying or admitting a result constant under `ctx`'s bounds.
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
    pub fn finite_native_result_values(
        &self,
        package: &CheckedPackage,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Vec<Value>>, ExpansionFailure> {
        let operation_clauses = package
            .checked()
            .operation_clauses()
            .iter()
            .filter(|clause| {
                clause.declaring() == declaring && clause.operation_name() == operation
            });
        if let Some(values) = frames::finite_result_constants(
            operation_clauses,
            result_type,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ExpansionFailure::from_stop)?
        {
            return Ok(Some(values));
        }
        let state_clauses = package.checked().state_clauses().iter().filter(|clause| {
            clause.operation().is_some_and(|selected| {
                selected.declaring() == declaring && selected.declaration().name() == operation
            })
        });
        frames::finite_state_result_constants(
            state_clauses,
            result_type,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ExpansionFailure::from_stop)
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
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        Ok(self.has_native_result_domain(result_type, ctx)?
            || self
                .finite_native_result_values(package, declaring, operation, result_type, ctx)?
                .is_some())
    }

    /// Pull only the first member through the ORIGINAL initial generator.
    /// Metadata loans return no Value; native choices use the same constructor
    /// after those loans end. A stopped operation is never native exhaustion.
    #[implements("FR-226-AC-13")]
    pub(crate) fn first_initial_with_constructor(
        &self,
        construct: &walk::DiagnosticValueConstructor<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionFailure> {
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
        ctx: &EvalContext<'_>,
    ) -> Result<Option<domain::Domain>, ExpansionFailure> {
        self.value_domain_with_clock_selectors(value_type, objects, None, ctx)
    }

    fn value_domain_with_clock_selectors(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        selectors: Option<&domain::ClockSelectorMaxima>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<domain::Domain>, ExpansionFailure> {
        let Some(clock_references) = self.clock_references_for(value_type, selectors, ctx)? else {
            return Ok(None);
        };
        let bits = match self
            .max_value_bits
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            0 => None,
            bits => Some(bits),
        };
        let references = domain::ReferenceDomains::plain(objects, &clock_references, ctx)
            .with_tester_quantities(self.tester_quantities());
        domain::Domain::of_bounded_with_references(
            value_type,
            &references,
            self.types,
            &self.record_orders,
            bits,
        )
        .map_err(clock_domain::construction_stop)
    }

    fn tester_quantities(&self) -> bool {
        self.tester_quantities
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    pub(super) fn reset_value_bound_cuts(&self) {
        // A remembered stop would skip the expansion that records the cuts.
        self.forget_bounded_expansions();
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
    ///
    /// # Errors
    /// The kernel stop of a key, bound, copy or retained-value admission, or
    /// a stopped domain expansion, under `ctx`.
    pub fn boundary_partitions(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ModelBoundaryPartition>, ModelKeyExpansionError> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let mut partitions = Vec::new();
        let one = Integer::one();
        let mut roots = self.rooted_domains(ctx)?;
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
                .then_with(|| left_node.cmp(right_node))
                .then_with(|| left_path.cmp(right_path))
        });
        for (node, path, value_type) in roots {
            match &value_type {
                ValueType::Int(domain) => {
                    let lower = domain.lower();
                    let upper = domain.upper();
                    let domain = StorageBox::admitted(
                        domain.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?;
                    for (kind, value) in [
                        (
                            ModelBoundaryKind::LowerRefusal,
                            integer_arithmetic(IntegerArithmetic::Subtract(lower, &one), ctx)?,
                        ),
                        (
                            ModelBoundaryKind::LowerEndpoint,
                            lower.checked_copy(bounds, storage)?,
                        ),
                        (
                            ModelBoundaryKind::UpperEndpoint,
                            upper.checked_copy(bounds, storage)?,
                        ),
                        (
                            ModelBoundaryKind::UpperRefusal,
                            integer_arithmetic(IntegerArithmetic::Add(upper, &one), ctx)?,
                        ),
                    ] {
                        partitions.push(ModelBoundaryPartition {
                            node: node.clone(),
                            path: path.clone(),
                            domain: domain.clone(),
                            kind,
                            value: StorageBox::admitted(value, bounds, storage)?,
                            text_value: None,
                            text_profile: None,
                            status: None,
                        });
                    }
                }
                ValueType::Text(text_type) => {
                    let domain = StorageBox::admitted(
                        IntegerInterval::construct(
                            Integer::from(text_type.min()),
                            Integer::from(text_type.max()),
                            bounds,
                            storage,
                        )?,
                        bounds,
                        storage,
                    )?;
                    for (kind, length, text) in text_boundary_specs(text_type, bounds, storage)? {
                        partitions.push(ModelBoundaryPartition {
                            node: node.clone(),
                            path: path.clone(),
                            domain: domain.clone(),
                            kind,
                            value: StorageBox::admitted(Integer::from(length), bounds, storage)?,
                            text_value: Some(text),
                            text_profile: Some(text_type.profile()),
                            status: None,
                        });
                    }
                }
                _ => {}
            }
        }
        Ok(partitions)
    }

    /// [`Self::domains`], each with the child-index path below its node at
    /// which the root sits (FSpec FR-331): empty for a population, `[0, f]`
    /// for a field, `[1, o, p]` for a parameter, `[2, o]` for a result.
    ///
    /// # Errors
    /// The kernel stop of a key, type copy or domain expansion under `ctx`.
    pub fn rooted_domains(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(NodeKey, Vec<u32>, ValueType)>, ModelKeyExpansionError> {
        self.member_domains(MemberDomainView::Classified, ctx)
    }

    /// FR-190 bounded roots, retaining each declared value type rather than
    /// reducing non-enumerable domains to the requires-bound marker type.
    /// Includes operation results, which are computed rather than generated.
    fn generation_domains(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(NodeKey, Vec<u32>, ValueType)>, ModelKeyExpansionError> {
        self.member_domains(MemberDomainView::Declared, ctx)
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
    fn member_domains(
        &self,
        view: MemberDomainView,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(NodeKey, Vec<u32>, ValueType)>, ModelKeyExpansionError> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let declared = matches!(view, MemberDomainView::Declared);
        let classified = matches!(view, MemberDomainView::Classified);
        let tester_quantities = classified && self.tester_quantities();
        let finite = if tester_quantities {
            domain::finite_tester_domain
        } else {
            domain::finite
        };
        let mut roots = Vec::new();
        let mut root = |node: NodeKey,
                        base: Vec<u32>,
                        value_type: &ValueType|
         -> Result<(), ModelKeyExpansionError> {
            if declared {
                roots.push((node, base, value_type.checked_copy(bounds, storage)?));
                return Ok(());
            }
            let range = matches!(value_type, ValueType::Integer)
                .then(|| {
                    self.proof_integer_ranges.get(&DomainKey::Node {
                        node: node.clone(),
                        path: base.clone(),
                    })
                })
                .flatten();
            let value_type = match range {
                Some(range) => ValueType::Int(range.checked_copy(bounds, storage)?),
                None => value_type.checked_copy(bounds, storage)?,
            };
            if !classified {
                roots.push((node, base, value_type));
                return Ok(());
            }
            let value_type = if tester_quantities
                && matches!(
                    value_type,
                    ValueType::BoundedQuantity(_) | ValueType::CarriedQuantity(_)
                ) {
                value_type
            } else {
                root_classification_type(value_type)
            };
            let size_bits = self
                .max_value_bits
                .load(std::sync::atomic::Ordering::Relaxed);
            let bounded = if matches!(&value_type, ValueType::Population(_))
                || domain::enumerable(&value_type)
            {
                value_type
            } else if finite(&value_type, self.types, ctx)? {
                // A finite enum, record or tuple (STD-508), its extent
                // read whole.
                ValueType::Boolean
            } else if matches!(&value_type, ValueType::Integer) && size_bits > 0 {
                let power = Integer::from(2_u64).pow(
                    &Integer::from(u64::from(size_bits)),
                    bounds,
                    storage,
                )?;
                let extent =
                    integer_arithmetic(IntegerArithmetic::Subtract(&power, &Integer::one()), ctx)?;
                let lower = integer_arithmetic(IntegerArithmetic::Negate(&extent), ctx)?;
                ValueType::Int(IntegerInterval::construct(lower, extent, bounds, storage)?)
            } else {
                value_type
            };
            roots.push((node, base, bounded));
            Ok(())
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
                bounds,
                storage,
            )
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
                        type_node(&owner)?,
                        vec![1, ordinal, declared_position],
                        value_type,
                    )?;
                }
                if let Some(result) = operation.result() {
                    root(type_node(&owner)?, vec![2, ordinal], result)?;
                }
            }
        }
        let granted = self.granted(bounds, storage)?;
        let mut field_types: BTreeMap<&DeclarationKey, ValueType> = BTreeMap::new();
        for field in self.fields.values().flat_map(|fields| fields.iter()) {
            let declared = field.value_type.checked_copy(bounds, storage)?;
            let value_type = if field.optional {
                ValueType::option(declared, bounds, storage)?
            } else {
                declared
            };
            field_types.insert(&field.key, value_type);
        }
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
                    let unbounded = ValueType::collection(
                        filament_exact::CollectionType::new(
                            filament_exact::CollectionKind::Sequence,
                            ValueType::Boolean,
                            None,
                        ),
                        bounds,
                        storage,
                    )?;
                    root(type_node(owner)?, vec![0, *ordinal], &unbounded)?;
                } else {
                    root(type_node(owner)?, vec![0, *ordinal], value_type)?;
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
                fsl_semantics::model::key::population_node_key(population, bounds, storage)?,
                Vec::new(),
                &ValueType::Population(bound),
            )?;
        }
        Ok(roots)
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
    pub fn instances(
        &self,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<ModelInstance>, NotSimulated> {
        let ValueType::Reference(parameter) = over else {
            return Ok(Vec::new());
        };
        footprints::universe::instances_legacy(
            self,
            parameter,
            &footprints::universe::Legacy { bounds, storage },
        )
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
    ) -> Result<Result<Vec<ModelInstance>, UniverseError>, ExpansionFailure> {
        use footprints::universe::UniverseError;
        walk::prepare_diagnostic_metadata(self, construct, &mut |values| {
            match footprints::universe::instances_with_values(self, parameter, values, identity) {
                // A construction stop is the request's, never a universe error.
                Err(UniverseError::Build(footprints::FootprintBuildError::Key(original))) => {
                    Err(original)
                }
                other => Ok(other),
            }
        })
    }

    /// FR-125 "Instancing", the one admission and de-duplication rule of
    /// [`Self::instances`] and [`Self::instances_with_context`]. The caller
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
    pub fn claim_instances(
        &self,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ClaimInstances, NoClaimInstances> {
        let instances = self
            .instances(over, bounds, storage)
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
    pub fn claim_bindings(
        &self,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ClaimBindings, NotSimulated> {
        match self.claim_instances(over, bounds, storage) {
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
    /// [`NotSimulated`] naming that outcome, or the kernel stop of a
    /// conformance query under `bounds` and `storage`.
    pub fn check_parameter_bound(
        &self,
        object: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), NotSimulated> {
        self.universe_members(object, bounds, storage).map(|_| ())
    }

    /// Whether some initial state of the subject exists.
    #[must_use]
    pub fn has_initial_state(&self) -> bool {
        !self.initial_base.is_empty()
    }

    /// The conflicting identity two initial member records make, among the
    /// populations that overlap the object type `parameter`.
    ///
    /// # Errors
    /// The kernel stop of a conformance query under `bounds` and `storage`.
    pub fn identity_conflict(
        &self,
        parameter: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<crate::simulation::ConflictingIdentity>, Stop> {
        if self.split_identities.is_empty() {
            return Ok(None);
        }
        let mut overlapping: BTreeSet<&DeclarationKey> = BTreeSet::new();
        for population in &self.populations {
            if self.overlaps(population, parameter, bounds, storage)? {
                overlapping.insert(&population.key);
            }
        }
        Ok(self.conflict_among(&|population| overlapping.contains(population)))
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
    /// As [`Self::instances`], and the kernel stop of a conformance query
    /// under `bounds` and `storage`.
    #[implements("FR-315-AC-59")]
    pub fn hyper_bindable(
        &self,
        object: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<ModelInstance>, NotSimulated> {
        if !self.initial_base.is_empty() {
            return self.instances(&ValueType::Reference(object.clone()), bounds, storage);
        }
        let mut seen = BTreeSet::new();
        Ok(self
            .universe_members(object, bounds, storage)?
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<impl Iterator<Item = (&'s DeclarationKey, &'s str)> + 's, NotSimulated> {
        self.universe_members_where(
            &|population| Ok(self.overlaps(population, parameter, bounds, storage)?),
            bounds,
            storage,
        )
    }

    /// Every declared key in each population `admits` selects, including keys
    /// no initial state holds. Populations follow declaration identity text
    /// order and their keys keep the order of each universe list.
    fn universe_members_where<'s>(
        &'s self,
        admits: &dyn Fn(
            &fsl_semantics::model::state::StatePopulation,
        ) -> Result<bool, NotSimulated>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<impl Iterator<Item = (&'s DeclarationKey, &'s str)> + 's, NotSimulated> {
        let admitting = footprints::universe::admitting(
            self,
            &mut |population| admits(population),
            &footprints::universe::Legacy { bounds, storage },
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
    pub fn excluded_keys(
        &self,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<String>, NotSimulated> {
        let ValueType::Reference(parameter) = over else {
            return Ok(Vec::new());
        };
        footprints::universe::excluded_legacy(
            self,
            parameter,
            &footprints::universe::Legacy { bounds, storage },
        )
    }

    /// List policy instances in the existing deterministic order, reserving
    /// full new capacities from the context's builder budget before growth.
    /// The ordinary instance API remains unchanged.
    ///
    /// # Errors
    /// The original instance admission, a storage stop, cancellation or
    /// allocation/encoding refusal; no partial instance list is returned.
    #[implements("FR-125-AC-8", "FR-125-AC-10")]
    #[implements("FR-255-AC-69")]
    pub fn instances_with_context(
        &self,
        over: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ModelInstance>, crate::automaton::PolicyStateError> {
        use crate::automaton::PolicyStateError;
        use fsl_eval_kernel::policy_budget::{declaration_bytes, Budget};
        let budget = Budget::new(ctx.bounds(), ctx.builder());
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
            budget.bounds(),
            budget.storage(),
        )
        .map_err(Budget::<PolicyStateError>::stop)?;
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
        let mut selected = BoundedKeys {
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
            let (bounds, storage) = (budget.bounds(), budget.storage());
            let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
                self.types
                    .conforms(sub, sup, bounds, storage)
                    .map_err(|stop| {
                        crate::automaton::PolicyStateError::NativeKey(ModelKeyError::from(stop))
                    })
            };
            if conforms(member, parameter)? || conforms(parameter, member)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `population` overlaps the object type `parameter` (FR-125
    /// Instancing): one of its member types conforms to `parameter` or
    /// `parameter` conforms to one of them.
    ///
    /// # Errors
    /// The kernel stop of a conformance query under `bounds` and `storage`.
    pub fn overlaps(
        &self,
        population: &fsl_semantics::model::state::StatePopulation,
        parameter: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        for member in &population.member_types {
            let Some(member) = self.model.type_identity(member) else {
                continue;
            };
            if self.types.conforms(&member, parameter, bounds, storage)?
                || self.types.conforms(parameter, &member, bounds, storage)?
            {
                return Ok(true);
            }
        }
        Ok(false)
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<ObjectReference, InternalFault>, StopRecord> {
        self.bound_reference_using(
            over,
            instance,
            &footprints::universe::Legacy { bounds, storage },
        )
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<ObjectReference, InternalFault>, StopRecord> {
        self.written_reference_using(
            declared,
            instance,
            &footprints::universe::Legacy { bounds, storage },
        )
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
            for (population, object_type) in records.iter() {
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
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionFailure> {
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
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionFailure> {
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
    ) -> Result<Result<ObjectReference, InternalFault>, ExpansionFailure> {
        self.diagnostic_budget
            .as_ref()
            .ok_or_else(|| walk::stop(BROKEN))?;
        let mut native = None;
        let constructed = construct(&mut |ctx, _session, _admission| {
            let mut values = domain::values::Values::new(ctx);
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
    ///
    /// # Errors
    /// The kernel stop of a reference or conformance query under `bounds`
    /// and `storage`; a stopped computation is not cached.
    pub(crate) fn universe_declaring(
        &self,
        field: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<ObjectReference>>, fsl_foundation::stop_record::StopRecord> {
        let cached = self
            .declaring
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(field)
            .cloned();
        if let Some(objects) = cached {
            return Ok(objects);
        }
        let objects = self.compute_universe_declaring(field, bounds, storage)?;
        Ok(self
            .declaring
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(field.clone())
            .or_insert(objects)
            .clone())
    }

    #[implements("FR-155-AC-2")]
    fn compute_universe_declaring(
        &self,
        field: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<ObjectReference>>, fsl_foundation::stop_record::StopRecord> {
        let mut objects = Vec::new();
        for (type_key, fields) in &self.fields {
            if !fields.iter().any(|declared| &declared.key == field) {
                continue;
            }
            let Some(identity) = self.model.type_identity(type_key) else {
                return Ok(None);
            };
            let over = ValueType::Reference(identity.clone());
            let instances = match self.instances(&over, bounds, storage) {
                Ok(instances) => instances,
                Err(NotSimulated::Stopped(stop)) => return Err(stop),
                Err(_) => return Ok(None),
            };
            for instance in instances {
                let Ok(reference) =
                    self.bound_reference(identity.clone(), &instance, bounds, storage)?
                else {
                    return Ok(None);
                };
                objects.push(reference);
            }
            let excluded = match self.excluded_keys(&over, bounds, storage) {
                Ok(excluded) => excluded,
                Err(NotSimulated::Stopped(stop)) => return Err(stop),
                Err(_) => return Ok(None),
            };
            for key in excluded {
                match self.model.object_reference(type_key, &key, bounds, storage) {
                    Ok(reference) => objects.push(reference),
                    Err(failure) => match failure.stop_record() {
                        Some(record) => return Err(record),
                        None => return Ok(None),
                    },
                }
            }
        }
        objects.sort();
        objects.dedup();
        Ok((!objects.is_empty()).then_some(objects))
    }

    /// The non-abstract object types `effect` creates (FR-013): each conforms
    /// to a `creates` entry.
    ///
    /// # Errors
    /// The kernel stop of a conformance query under `bounds` and `storage`.
    fn creatable_types(
        &self,
        effect: &OperationEffect,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<DeclarationKey>, Stop> {
        let mut creatable = Vec::new();
        for declaration in self.types.object_types() {
            let Some(key) = self.model.type_key(declaration.key()) else {
                continue;
            };
            if self.model.is_abstract(key) {
                continue;
            }
            let mut conforms = false;
            for grant in &effect.creates {
                if let Some(target) = self.model.type_identity(grant) {
                    if self
                        .types
                        .conforms(&declaration.key(), &target, bounds, storage)?
                    {
                        conforms = true;
                        break;
                    }
                }
            }
            if conforms {
                creatable.push(key.clone());
            }
        }
        creatable.sort();
        Ok(creatable)
    }
}

/// Copy a checked operation effect into finite object/field actions. Dynamic
/// receiver and parameter references remain selectors in the IR; fixed type
/// effects are constrained by the same checked type declaration keys.
#[implements("FR-1070-AC-5")]
fn native_admission_stop(failure: AdmissionFailure) -> ExpansionFailure {
    match failure {
        AdmissionFailure::Stopped(stop) => ExpansionFailure::from_stop(stop),
        AdmissionFailure::Recorded(record) => ExpansionFailure::Stopped(record),
        _ => ExpansionFailure::fault(BROKEN),
    }
}

fn native_integer_bound<E>(
    value: &Integer,
    ctx: &EvalContext<'_>,
) -> Result<(String, Arc<Integer>), NativeIrExportError<E>> {
    let text = value
        .to_decimal_text(ctx.bounds(), ctx.builder())
        .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
    let copy = value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map_err(|stop| NativeIrExportError::Model(ExpansionFailure::from_stop(stop)))?;
    Ok((text.as_str().to_owned(), Arc::new(copy)))
}

fn native_domain_at<E>(
    value_type: &ValueType,
    layout: &NativeStateLayout,
    ctx: &EvalContext<'_>,
    locus: NativeSourceLocus,
) -> Result<NativeValueDomain, NativeIrExportError<E>> {
    match native_ir::native_value_domain(value_type, layout, &mut |integer| {
        native_integer_bound(integer, ctx)
    }) {
        Ok(domain) => Ok(domain),
        Err(native_ir::NativeDomainFailure::Unsupported(kind)) => {
            Err(NativeIrExportError::Unsupported { kind, locus })
        }
        Err(native_ir::NativeDomainFailure::Export(error)) => Err(error),
    }
}

fn native_operation_frame<E>(
    application: &Application<'_>,
    layout: &NativeStateLayout,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<native_ir::NativeFrameAction>, NativeIrExportError<E>> {
    use native_ir::{NativeFrameAction as Action, NativeFrameObject as Object};

    let effect = application.declaration.effect();
    let mut frame = Vec::new();
    let mut next_candidate_slot = u32::try_from(application.declaration.parameters().len())
        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;

    // Reference frame enumeration visits deletions before creation and field
    // dimensions. Keep one binary choice for every fixed identity that can
    // match a type-wide delete; membership is still evaluated by the kernel.
    let mut delete_arguments = Vec::new();
    for name in &effect.deletes_arguments {
        meter().map_err(NativeIrExportError::Meter)?;
        let Some(index) = application
            .declaration
            .parameters()
            .iter()
            .position(|(parameter, _)| parameter == name)
        else {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::Frame,
                locus: NativeSourceLocus {
                    declaration: application.key.clone(),
                    node: NativeIrNodeIdentity::Declaration(application.key.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            });
        };
        delete_arguments
            .push(u32::try_from(index).map_err(|_| NativeIrExportError::UnrepresentableLayout)?);
    }
    for (object_index, object) in layout.objects.iter().enumerate() {
        meter().map_err(NativeIrExportError::Meter)?;
        let by_type = object.variants.iter().any(|variant| {
            effect
                .deletes
                .iter()
                .any(|target| variant.conforms_to.contains(target))
        });
        if !by_type && !effect.deletes_receiver && delete_arguments.is_empty() {
            continue;
        }
        frame.push(Action::DeleteMatchingType {
            object: Object::Fixed(
                u32::try_from(object_index)
                    .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
            ),
            types: effect.deletes.clone(),
            receiver: effect.deletes_receiver,
            arguments: delete_arguments.clone(),
            selection_slot: next_candidate_slot,
        });
        next_candidate_slot = next_candidate_slot
            .checked_add(1)
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    }

    // A create choice belongs to one identity slot. Zero leaves it absent;
    // each positive digit selects one checked concrete variant. Its field
    // value dimensions remain attached to that variant and are enumerated
    // only when the corresponding create digit is selected.
    if !effect.creates.is_empty() {
        for (object_index, object) in layout.objects.iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            let mut variants = Vec::new();
            for variant in &object.variants {
                meter().map_err(NativeIrExportError::Meter)?;
                if !effect
                    .creates
                    .iter()
                    .any(|target| variant.conforms_to.contains(target))
                {
                    continue;
                }
                let mut fields = Vec::new();
                for field in &variant.fields {
                    meter().map_err(NativeIrExportError::Meter)?;
                    fields.push(native_ir::NativeCreateField {
                        field: field.index,
                        value_slot: next_candidate_slot,
                        domain: field.domain.clone(),
                        optional: field.optional,
                    });
                    next_candidate_slot = next_candidate_slot
                        .checked_add(1)
                        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
                }
                variants.push(native_ir::NativeCreateVariant {
                    declaration: variant.declaration.clone(),
                    fields,
                });
            }
            if !variants.is_empty() {
                frame.push(Action::Create {
                    population: object.identity.population.clone(),
                    object: u32::try_from(object_index)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
                    choice_slot: next_candidate_slot,
                    variants,
                });
                next_candidate_slot = next_candidate_slot
                    .checked_add(1)
                    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
            }
        }
    }

    // Existing-object writes follow membership choices. Every action keeps a
    // distinct value dimension so equal writes and frame order are retained.
    for (object_index, object) in layout.objects.iter().enumerate() {
        meter().map_err(NativeIrExportError::Meter)?;
        let mut fields = BTreeSet::new();
        for variant in &object.variants {
            for field in &variant.fields {
                if effect.modifies.contains(&field.declaration) {
                    fields.insert(field.index);
                }
            }
        }
        for field in fields {
            meter().map_err(NativeIrExportError::Meter)?;
            frame.push(Action::WriteField {
                object: Object::Fixed(
                    u32::try_from(object_index)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
                ),
                field,
                value_slot: next_candidate_slot,
            });
            next_candidate_slot = next_candidate_slot
                .checked_add(1)
                .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        }
    }

    let mut receiver_fields = BTreeSet::new();
    for declaration in &effect.receiver_modifies {
        meter().map_err(NativeIrExportError::Meter)?;
        for object in &layout.objects {
            for variant in &object.variants {
                for field in &variant.fields {
                    if &field.declaration == declaration {
                        receiver_fields.insert(field.index);
                    }
                }
            }
        }
    }
    for field in receiver_fields {
        meter().map_err(NativeIrExportError::Meter)?;
        frame.push(Action::WriteField {
            object: Object::Receiver(0),
            field,
            value_slot: next_candidate_slot,
        });
        next_candidate_slot = next_candidate_slot
            .checked_add(1)
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    }

    Ok(frame)
}

fn native_value_from_ordinal(
    value_type: &ValueType,
    domain: &NativeValueDomain,
    ordinal: u128,
    _ctx: &EvalContext<'_>,
) -> Result<Value, ExpansionFailure> {
    use native_ir::NativeValueDomain as Domain;
    let value = match (value_type, domain) {
        (ValueType::Boolean, Domain::Boolean) if ordinal <= 1 => Value::Boolean(ordinal != 0),
        (ValueType::Float(float_type), Domain::Binary64)
            if float_type.width() == filament_exact::IeeeWidth::Binary64 =>
        {
            let bits = u64::try_from(ordinal).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            Value::Float(filament_exact::IeeeValue::binary64(bits))
        }
        (
            ValueType::Int(_),
            Domain::Integer {
                lower_value,
                upper_value,
                ..
            },
        ) => {
            let offset = u64::try_from(ordinal).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let value = integer_arithmetic(
                IntegerArithmetic::Add(lower_value, &Integer::from(offset)),
                _ctx,
            )
            .map_err(ExpansionFailure::from_stop)?;
            if &value > upper_value.as_ref() {
                return Err(ExpansionFailure::fault(BROKEN));
            }
            Value::Integer(value)
        }
        (ValueType::Enum(shape), Domain::Enumeration { variants, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let variant = variants
                .get(index)
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            if shape.variants().nth(index) != Some(variant) {
                return Err(ExpansionFailure::fault(BROKEN));
            }
            Value::Enum(
                filament_exact::EnumMember::construct(
                    variant.clone(),
                    u32::try_from(index).map_err(|_| ExpansionFailure::fault(BROKEN))?,
                    _ctx.bounds(),
                    _ctx.builder(),
                )
                .map_err(ExpansionFailure::from_stop)?,
            )
        }
        (ValueType::Reference(effective), Domain::Reference { identities, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let reference = identities
                .get(index)
                .filter(|reference| reference.reference.object_type() == effective)
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            Value::Reference(reference.reference.clone())
        }
        (ValueType::Option(inner_type), Domain::Optional { .. }) if ordinal == 0 => {
            let payload_type = inner_type
                .payload()
                .checked_copy(_ctx.bounds(), _ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            match filament_exact::OptionValue::construct_admitted(
                payload_type,
                None,
                _ctx.bounds(),
                _ctx.builder(),
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => {
                    return Err(ExpansionFailure::from_stop(stop))
                }
            }
        }
        (ValueType::Option(inner_type), Domain::Optional { inner, .. }) => {
            let payload =
                native_value_from_ordinal(inner_type.payload(), inner, ordinal - 1, _ctx)?;
            let payload_type = inner_type
                .payload()
                .checked_copy(_ctx.bounds(), _ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            match filament_exact::OptionValue::construct_admitted(
                payload_type,
                Some(payload),
                _ctx.bounds(),
                _ctx.builder(),
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => {
                    return Err(ExpansionFailure::from_stop(stop))
                }
            }
        }
        _ => return Err(ExpansionFailure::fault(BROKEN)),
    };
    Ok(value)
}

/// A model key or domain expansion failure before any state is explored. A
/// kernel stop stays the stop and a key with no encoding keeps its refusal;
/// an explorer stop keeps its allocation, as native domain construction
/// reports it; any other key refusal is a fault of the admitted model.
impl From<ModelKeyExpansionError> for NotSimulated {
    fn from(error: ModelKeyExpansionError) -> Self {
        match error {
            ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => Self::Stopped(stop),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(refusal)) => {
                Self::KeyEncoding(refusal)
            }
            ModelKeyExpansionError::Key(_) => {
                Self::Extent(fsl_semantics::family::ClassifyFailure::Fault(
                    InternalFault::new("model-simulation", "model-key-of-an-admitted-model"),
                ))
            }
            ModelKeyExpansionError::Expansion(stop) => Self::native_construction(stop),
        }
    }
}

/// A state key error of a state this system built, as the explorer's stop:
/// a kernel stop stays the stop; a state of this system with no canonical
/// key is a broken invariant.
pub(crate) fn state_key_stop(error: crate::simulation::StateKeyError) -> ExpansionFailure {
    match error {
        crate::simulation::StateKeyError::Stopped(stop) => ExpansionFailure::Stopped(stop),
        crate::simulation::StateKeyError::Encoding(_) => walk::stop(BROKEN),
        crate::simulation::StateKeyError::NotAStop(stop) => ExpansionFailure::from_stop(stop.0),
    }
}

/// A restore failure as the explorer's stop: a kernel stop stays the stop;
/// a payload this system packed that does not restore is a broken invariant.
fn restore_stop(error: ModelRestoreError) -> ExpansionFailure {
    match error {
        ModelRestoreError::Key(ModelKeyError::Stopped(stop)) => ExpansionFailure::Stopped(stop),
        ModelRestoreError::Key(_) | ModelRestoreError::Malformed(_) => walk::stop(BROKEN),
    }
}

/// A model key or domain expansion failure met while admitting a system. A
/// kernel stop stays the stop, whether the key or the expansion carries it; an
/// expansion incomplete for another reason keeps its catalog cause and the
/// limit it reached, as the explorer reports it; a broken invariant or a key
/// refusal outside a stop is a fault of the admitted model.
fn expansion_failure(error: ModelKeyExpansionError) -> AdmissionFailure {
    let stop = match error {
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
            return AdmissionFailure::Recorded(stop)
        }
        ModelKeyExpansionError::Key(_) => return fault("model-key-of-an-admitted-model"),
        ModelKeyExpansionError::Expansion(stop) => stop,
    };
    match stop {
        ExpansionFailure::Stopped(record) => AdmissionFailure::Recorded(record),
        ExpansionFailure::Allocation { requested_bytes } => {
            AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
                catalog: fsl_foundation::diagnostic::ALLOCATION_FAILED,
                fields: std::collections::BTreeMap::from([(
                    "requested",
                    requested_bytes.to_string(),
                )]),
                path: Vec::new(),
                kernel: None,
            }))
        }
        ExpansionFailure::Fault(code)
            if fsl_foundation::diagnostic::category_of(&code)
                == Some(filament_semantic_value::catalog::Category::InternalFailure) =>
        {
            fault("model-domain-expansion")
        }
        ExpansionFailure::Fault(code) => AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
            catalog: code,
            fields: std::collections::BTreeMap::new(),
            path: Vec::new(),
            kernel: None,
        })),
    }
}

/// A universe admission failure as the system's admission failure: the
/// original refusal, or the poll stop of the route's bounds unchanged.
fn universe_failure(failure: FiniteReplayAdmissionError) -> AdmissionFailure {
    match failure {
        FiniteReplayAdmissionError::Admission(failure) => failure,
        FiniteReplayAdmissionError::Setup(crate::automaton::PolicyStateError::Stopped(stop)) => {
            AdmissionFailure::Recorded(stop)
        }
        FiniteReplayAdmissionError::Setup(crate::automaton::PolicyStateError::NativeKey(
            ModelKeyError::Stopped(stop),
        )) => AdmissionFailure::Recorded(stop),
        FiniteReplayAdmissionError::Setup(_) => fault("universe-admission-polls-only-bounds"),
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(ModelBoundaryKind, u64, String)>, Stop> {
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
    let mut specs: Vec<_> = boundaries
        .into_iter()
        .map(|(kind, length)| (kind, length, text_nul_value(length)))
        .collect();
    specs.extend(text_normalization_specs(text_type, bounds, storage)?);
    Ok(specs)
}

fn text_normalization_specs(
    text_type: &filament_exact::TextType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(ModelBoundaryKind, u64, String)>, Stop> {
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
    // A witness longer than the domain is skipped below, not refused: it is
    // retained under the profile alone, then measured against the domain.
    // A minimum of 0 never exceeds the maximum, so the type always exists.
    let Ok(unbounded) = filament_exact::TextType::new(0, u64::MAX, profile) else {
        return Ok(Vec::new());
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut specs = Vec::new();
    for spelling in WITNESSES {
        let text = crate::value::stop::into_stop(filament_exact::text_from_str(
            spelling, &unbounded, bounds, storage,
        ))?;
        let retained = text.retained().to_owned();
        let length = profile.length(&retained, bounds, storage)?;
        if !(text_type.min()..=text_type.max()).contains(&length) || !seen.insert(retained.clone())
        {
            continue;
        }
        specs.push((ModelBoundaryKind::Normalization, length, retained));
    }
    Ok(specs)
}

/// The classify_extent input for a rooted quantity: quantity domains are
/// integral before the classifier decides whether the root is bounded.
/// Every other type is returned as it is, so no copy is made.
pub(crate) fn root_classification_type(value_type: ValueType) -> ValueType {
    match value_type {
        ValueType::Quantity(_) | ValueType::BoundedQuantity(_) | ValueType::CarriedQuantity(_) => {
            ValueType::Integer
        }
        other => other,
    }
}

impl TransitionSystem for ModelSystem<'_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionFailure;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        left.provenance() == right.provenance()
    }

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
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
    fn packed_state(
        &self,
        state: &Self::State,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<crate::simulation::PackedPayload>, ExpansionFailure> {
        if let Some(layout) = self.packed_layout_for(false, ctx)? {
            if let Some(snapshot) =
                PackedModelSnapshot::pack(layout, state, ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?
            {
                return Ok(Some(crate::simulation::PackedPayload::new(snapshot)));
            }
        }
        // A state with no canonical key keeps its ordinary representation;
        // a stop of its encoding ends the packing.
        let key = match self.state_key(state, identity_limits(), ctx) {
            Ok((key, _)) => key,
            Err(crate::simulation::StateKeyError::Encoding(_)) => return Ok(None),
            Err(crate::simulation::StateKeyError::Stopped(stop)) => {
                return Err(ExpansionFailure::Stopped(stop));
            }
            Err(crate::simulation::StateKeyError::NotAStop(stop)) => {
                return Err(ExpansionFailure::from_stop(stop.0));
            }
        };
        Ok(Some(crate::simulation::PackedPayload::new(
            CanonicalModelSnapshot::new(key, state.provenance().clone()),
        )))
    }

    #[implements("FR-101-AC-21")]
    fn restore_packed_state(
        &self,
        payload: &crate::simulation::PackedPayload,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Self::State, ExpansionFailure>> {
        if let Some(snapshot) = payload.downcast_ref::<PackedModelSnapshot>() {
            return Some(
                snapshot
                    .unpack(ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)
                    .and_then(|state| state.ok_or_else(|| walk::stop(BROKEN))),
            );
        }
        let snapshot = payload.downcast_ref::<CanonicalModelSnapshot>()?;
        Some(
            self.restore_state_key_for_reconstruction(snapshot.key(), identity_limits(), ctx)
                .map(|state| state.with_provenance(snapshot.provenance().clone()))
                .map_err(restore_stop),
        )
    }

    #[implements("FR-101-AC-2")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, crate::simulation::StateKeyError> {
        self.canonical_state_key_ref_with_identity(state, identity, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        match self.native_successors.get() {
            Some(kernel) => kernel.successors(self, state, ctx),
            None => walk::expand_state(self, state, None, ctx),
        }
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
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), ExpansionFailure>> {
        Some(self.canonicalise(state, group, ctx.bounds(), ctx.builder()))
    }

    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), ModelKeyExpansionError>> {
        Some(self.canonicalise_with_identity(state, group, identity, ctx.bounds(), ctx.builder()))
    }

    fn holds_constraint(
        &self,
        state: &Self::State,
        constraint: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ConstraintValue, ExpansionFailure>> {
        Some(self.constraint_value(state, constraint, ctx))
    }

    /// FR-634: the invariant findings of `state` alone, `None` for a package
    /// declaring no invariant and no member bound.
    fn state_findings(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionFailure>> {
        (!self.clauses.invariants.is_empty() || !self.member_bounds.is_empty())
            .then(|| self.invariant_findings_alone(state, ctx))
    }

    /// FR-634: every invariant of `state` undetermined with `stop`'s cause,
    /// and its member-bound findings; empty when its objects cannot be
    /// referenced, so no object can be named.
    fn stopped_findings(
        &self,
        state: &Self::State,
        stop: ExpansionFailure,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Self::Finding>, ExpansionFailure> {
        contracts::stopped_invariants(self, state, stop.catalog_code(), ctx)
    }

    /// FR-162: [`ModelSystem::footprint`], which reads the transition alone.
    fn footprint(
        &self,
        transition: &Self::TransitionId,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Footprint, ExpansionFailure>> {
        Some(
            ModelSystem::footprint(self, transition, ctx).map_err(|error| match error {
                FootprintError::Stopped(stop) => ExpansionFailure::Stopped(stop),
                FootprintError::Allocation { requested_bytes } => {
                    ExpansionFailure::Allocation { requested_bytes }
                }
                FootprintError::Fault(code) => ExpansionFailure::Fault(code),
                FootprintError::Refused(_)
                | FootprintError::UnknownTransition
                | FootprintError::UnknownConstraint => ExpansionFailure::Fault(BROKEN),
            }),
        )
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

/// A run view's initial states: its prescribed root, or the system's own.
enum ViewInitial<'s, 'a> {
    Override(Option<ModelSimState>),
    Generated(GeneratedInitial<'s, 'a>),
}

impl InitialStream<ModelSimState, ExpansionFailure> for ViewInitial<'_, '_> {
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        match self {
            Self::Override(state) => state.take().map(Ok),
            Self::Generated(generated) => generated.pull(ctx),
        }
    }
}

impl TransitionSystem for ModelRunView<'_, '_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionFailure;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        self.system.same_successor_payload(left, right)
    }

    #[implements("FR-752-AC-12")]
    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        match &self.initial_override {
            Some(state) => ViewInitial::Override(Some(state.clone())),
            None => ViewInitial::Generated(self.system.generated_initial()),
        }
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    #[implements("FR-101-AC-21")]
    fn packed_state(
        &self,
        state: &Self::State,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<crate::simulation::PackedPayload>, ExpansionFailure> {
        self.system.packed_state(state, ctx)
    }

    #[implements("FR-101-AC-21")]
    fn restore_packed_state(
        &self,
        payload: &crate::simulation::PackedPayload,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Self::State, ExpansionFailure>> {
        self.system.restore_packed_state(payload, ctx)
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

    #[implements("FR-752-AC-22")]
    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        if self.system.initial_domain {
            return walk::expand_state_for_test(
                self.system,
                state,
                self.omitted_clause.as_ref(),
                ctx,
            );
        }
        match &self.omitted_clause {
            Some(clause) => walk::expand_state_omitting_clause(self.system, state, clause, ctx),
            None => self.system.successors(state, ctx),
        }
    }

    #[implements("FR-752-AC-22")]
    fn state_findings(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionFailure>> {
        if self.system.initial_domain {
            None
        } else {
            self.system.state_findings(state, ctx)
        }
    }

    #[implements("FR-752-AC-22")]
    fn stopped_findings(
        &self,
        state: &Self::State,
        stop: ExpansionFailure,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Self::Finding>, ExpansionFailure> {
        if self.system.initial_domain {
            Ok(Vec::new())
        } else {
            self.system.stopped_findings(state, stop, ctx)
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
/// [`NotSimulated::Extent`] when classification stops;
/// [`NotSimulated::Stopped`] when `ctx` stops it.
pub fn check_model_bounds(
    system: &ModelSystem<'_>,
    position_limit: u64,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    check_model_bounds_with_clock_selectors(system, position_limit, None, ctx)
}

#[implements("FR-120-AC-38", "FR-752-AC-12")]
fn check_model_bounds_with_clock_selectors(
    system: &ModelSystem<'_>,
    position_limit: u64,
    selectors: Option<&domain::ClockSelectorMaxima>,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    use fsl_semantics::family::ClaimExtent;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let roots = system.rooted_domains(ctx)?;
    let borrowed: Vec<_> = roots
        .iter()
        .map(|(node, path, value_type)| (node.clone(), path.clone(), value_type))
        .collect();
    let extent = fsl_semantics::family::classify_extent_at(
        &borrowed,
        system.types,
        position_limit,
        bounds,
        storage,
    )
    .map_err(|failure| match failure {
        fsl_semantics::family::ClassifyFailure::Stopped(stop) => {
            NotSimulated::native_construction(ExpansionFailure::from_stop(stop))
        }
        failure => NotSimulated::Extent(failure),
    })?;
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
    check_model_bounds(system, position_limit, ctx)?;
    let domains = system.rooted_domains(ctx).map_err(NotSimulated::from)?;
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
                ctx,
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
            &mut *ctx,
        )
    } else {
        sample_request(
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
        )
    }?;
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
    let effects = effects_of_with_omitted_clause(
        system,
        &trace,
        omitted_clause.as_ref(),
        view.initial_override.as_ref(),
        ctx,
    )?;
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
    mut poll: impl FnMut() -> bool,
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
            |_, _| match bounds.poll() {
                Ok(()) => false,
                Err(stop) => {
                    stopped = Some(stop);
                    true
                }
            },
            |state, _, ctx| expand(system, state, identity_limits(), ctx),
            |observation, _| {
                if let crate::simulation::sample::SampleExpansion::Stopped(stop) =
                    &observation.expansion
                {
                    stop_limit = stop.limit();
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
    let coverage = crate::simulation::sampled_coverage(system, &traces, identity_limits(), ctx)?;
    Ok(SampledDraw {
        traces,
        coverage,
        stopped,
        stop_limits,
    })
}

/// The expansions of one run's sampled walks, kept so that a state the walks
/// reach again is expanded once. An expansion is a function of the state's
/// key and anchor alone (each expansion draws a fresh budget), so a hit is
/// the expansion the system would return. The run that makes the memo owns
/// it; it holds every state its walks reached and is dropped with the run.
pub struct WalkMemo {
    expansions: std::cell::RefCell<
        BTreeMap<crate::simulation::StateKey, AnchoredExpansions<SharedModelExpansion>>,
    >,
    ordered: std::cell::RefCell<
        std::collections::BTreeMap<
            crate::simulation::StateKey,
            AnchoredExpansions<OrderedModelExpansion>,
        >,
    >,
    /// The byte bound of the retained ordered expansions.
    cache: filament_exact::StorageBudget,
    /// The bytes the retained expansions reserved, released with the memo.
    retained: std::cell::RefCell<Option<filament_exact::StorageLease>>,
}

type AnchoredExpansions<E> = Vec<(Option<SelectedAnchor>, E)>;

type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;
type SharedModelExpansion = std::sync::Arc<ModelExpansion>;
type OrderedModelExpansion = std::sync::Arc<Expanded<ModelTransition, ModelSimState, ModelFinding>>;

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
            retained: std::cell::RefCell::new(None),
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

    #[implements("FR-166-AC-1")]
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
        use filament_exact::length_amount;

        let anchor = state.anchor();
        if let Some(found) = self.ordered.borrow().get(key).and_then(|anchors| {
            anchors
                .iter()
                .find(|(held, _)| held.as_ref() == anchor)
                .map(|(_, expanded)| expanded)
        }) {
            return Ok(found.clone());
        }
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
        if findings
            .iter()
            .any(|finding| !matches!(finding, ModelFinding::InvariantViolated { .. }))
        {
            return Ok(std::sync::Arc::new(expanded));
        }
        let mut units = length_amount(key.as_bytes().len())
            .saturating_add(length_amount(format!("{:?}", anchor).len()))
            .saturating_add(256);
        for successor in successors {
            units = units
                .saturating_add(length_amount(successor.key.as_bytes().len()).saturating_mul(2))
                .saturating_add(length_amount(
                    system.transition_key(&successor.transition)?.len(),
                ))
                .saturating_add(1024);
        }
        for finding in findings {
            if let ModelFinding::InvariantViolated { clause, anchor, .. } = finding {
                units = units
                    .saturating_add(length_amount(clause.len()))
                    .saturating_add(length_amount(anchor.name.len()))
                    .saturating_add(length_amount(key.as_bytes().len()))
                    .saturating_add(1024);
            }
        }
        let admitted = match self.cache.reserve(units) {
            Ok(lease) => {
                let mut retained = self.retained.borrow_mut();
                match retained.as_mut() {
                    Some(held) => held.merge(lease).is_ok(),
                    None => {
                        *retained = Some(lease);
                        true
                    }
                }
            }
            Err(_) => false,
        };
        let expanded = std::sync::Arc::new(expanded);
        if admitted {
            let mut ordered = self.ordered.borrow_mut();
            if let Some(anchors) = ordered.get_mut(key) {
                anchors.push((anchor.cloned(), expanded.clone()));
            } else {
                ordered.insert(key.clone(), vec![(anchor.cloned(), expanded.clone())]);
            }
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
        ctx.builder(),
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
