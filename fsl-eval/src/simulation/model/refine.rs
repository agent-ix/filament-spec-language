// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-140 (ADR-020 RM-7): the seam a refinement reads a model system through.
//!
//! A refinement's mapping rows are evaluated over a concrete state's
//! synthesized observation (ADR-016 ID-10) by the one clause evaluator
//! (FR-107), and the mapped abstract state is compared with the abstract
//! system's own states by FR-101's state key. Both need the system's private
//! state model, so this module is the one place the refinement reads it.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedRow;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{ObjectReference, Outcome, SemanticStop, Stop, Value};
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::{ModelState, StateField};
use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_exact::ValueType;
use filament_semantic_value::identity_limits::IdentityLimits;

use super::clock_domain::construction_stop;
use super::domain::Odometer;
use super::walk::{exhausted, stop};
use super::{
    admitted_types, encode, identity_limits, state_document, BoundedDomain, ClauseOutcome,
    ModelSimState, ModelSystem, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::expansion::{ExpansionFailure, ExpansionLimit};
use crate::simulation::key;
use crate::simulation::subject::InitialStateRefusal;
use crate::temporal::UndefinedCause;

/// The admission failure of observing a produced state over its custody.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn observation_failure(
    error: fsl_semantics::model::observation::ObservationPreparationError,
) -> AdmissionFailure {
    use fsl_semantics::model::observation::ObservationPreparationError;
    match error {
        ObservationPreparationError::Native(original) => original,
        ObservationPreparationError::Stopped(stop) => stop.into(),
        // A state this system produced carries admitted clock identities,
        // origins and objects.
        ObservationPreparationError::ClockIdentity(_)
        | ObservationPreparationError::Origins(_)
        | ObservationPreparationError::ObjectClosure(_) => {
            AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "state-observation",
                "a-produced-state-observes-its-admitted-custody",
            ))
        }
    }
}

/// The model's initial states, each built when pulled under the caller's
/// context so the caller can expand between pulls.
pub struct GeneratedInitial<'s, 'a> {
    source: InitialSource<'s, 'a>,
    #[cfg(feature = "test-support")]
    generated_initial: &'s std::sync::atomic::AtomicU64,
}

enum InitialSource<'s, 'a> {
    Domain(super::initial_domain::States<'s, 'a>),
    Staged(Box<super::Generated<'s>>),
}

impl GeneratedInitial<'_, '_> {
    /// The next initial state under the bounds of `ctx`; a stop ends them.
    #[implements("FR-126-AC-26", "FR-120-AC-37", "FR-752-AC-12")]
    pub fn pull(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        match &mut self.source {
            InitialSource::Domain(states) => {
                let state = states.next_with(ctx)?;
                #[cfg(feature = "test-support")]
                if state.is_ok() {
                    let _ = self.generated_initial.try_update(
                        std::sync::atomic::Ordering::Relaxed,
                        std::sync::atomic::Ordering::Relaxed,
                        |count| Some(count.saturating_add(1)),
                    );
                }
                Some(state)
            }
            InitialSource::Staged(generated) => generated.next_with(ctx),
        }
    }
}

impl crate::simulation::explore::InitialStream<ModelSimState, ExpansionFailure>
    for GeneratedInitial<'_, '_>
{
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        self.pull(ctx)
    }
}

/// The initial states admitted against a distinct-root budget, each recipe
/// projected and built when pulled under the caller's context.
pub struct AdmittedInitials<'s, 'a> {
    system: &'s ModelSystem<'a>,
    max_states: usize,
    symmetry: Option<&'s crate::simulation::SymmetryGroup>,
    identity: IdentityLimits,
    roots: RootIndex<'s>,
    initial: InitialProjections<'s, 'a>,
    index: usize,
    full_prefix: Option<usize>,
    done: bool,
}

impl<'s, 'a> AdmittedInitials<'s, 'a> {
    /// The next admitted state under the bounds of `ctx`; a refusal ends
    /// them.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    pub fn pull(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, InitialStateRefusal>> {
        loop {
            if self.done {
                return None;
            }
            let projection = self.initial.pull(ctx)?;
            let index = self.index;
            self.index += 1;
            let system = self.system;
            let admitted = projection
                .and_then(|(key, recipe)| system.admit_initial(self, index, key, recipe, ctx));
            self.done = admitted.is_err();
            if let Some(item) = admitted.transpose() {
                return Some(item);
            }
        }
    }
}

impl crate::simulation::explore::InitialStream<ModelSimState, InitialStateRefusal>
    for AdmittedInitials<'_, '_>
{
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ModelSimState, InitialStateRefusal>> {
        self.pull(ctx)
    }
}

struct Plan {
    base_index: usize,
    factors: std::rc::Rc<Vec<Factor>>,
    strides: Vec<u128>,
    combinations: u128,
}

enum ProjectionSource<'s, 'a> {
    Domain(super::initial_domain::Recipes<'s, 'a>),
    Staged {
        base_index: usize,
        current: Option<(Plan, u128)>,
    },
}

/// Each initial recipe with its projected root key, pulled one at a time.
struct InitialProjections<'s, 'a> {
    system: &'s ModelSystem<'a>,
    symmetry: Option<&'s crate::simulation::SymmetryGroup>,
    identity: IdentityLimits,
    source: ProjectionSource<'s, 'a>,
    done: bool,
}

impl<'s> InitialProjections<'s, '_> {
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn pull(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<(Vec<u8>, InitialRecipe<'s>), InitialStateRefusal>> {
        if self.done {
            return None;
        }
        let system = self.system;
        let next = match &mut self.source {
            ProjectionSource::Domain(recipes) => match recipes.next_with(ctx) {
                None => Ok(None),
                Some(recipe) => recipe
                    .map_err(InitialStateRefusal::Expansion)
                    .and_then(|recipe| {
                        let overrides = recipe
                            .overrides(ctx)
                            .map_err(InitialStateRefusal::Expansion)?
                            .ok_or_else(|| InitialStateRefusal::Expansion(stop(BROKEN)))?;
                        let key = system.initial_projection_key(
                            &recipe.base,
                            &overrides,
                            self.symmetry,
                            self.identity,
                            ctx,
                        )?;
                        Ok(Some((key, InitialRecipe::Domain(recipe))))
                    }),
            },
            ProjectionSource::Staged {
                base_index,
                current,
            } => system.staged_projection(base_index, current, self.symmetry, self.identity, ctx),
        };
        if !matches!(next, Ok(Some(_))) {
            self.done = true;
        }
        next.transpose()
    }
}

struct Factor {
    stage: usize,
    population: DeclarationKey,
    object: String,
    cardinality: u128,
}

enum InitialRecipe<'s> {
    Domain(super::initial_domain::Recipe),
    Staged {
        base: &'s ModelSimState,
        factors: std::rc::Rc<Vec<Factor>>,
        values: Vec<Value>,
    },
}

enum RootIndex<'s> {
    Resident(std::collections::BTreeSet<Vec<u8>>),
    Search(&'s std::cell::Cell<usize>),
    Mapping(usize),
}

/// What one row evaluation gave (ADR-020 RE-4, RE-5).
#[derive(Debug)]
pub enum RowReading {
    /// The row completed with this value.
    Value(Value),
    /// The row evaluated undefined, for this cause (RE-5).
    Undefined(UndefinedCause),
    /// The row was refused or incomplete: no value, and no refutation
    /// (RE-4).
    Undetermined(ClauseOutcome),
}

/// The observation of one state, which [`ModelSystem::read_row`] reads.
#[derive(Clone, Debug)]
pub struct StateObservation(
    fsl_semantics::model::observation::Observation,
    std::sync::Arc<()>,
);

impl StateObservation {
    /// The admitted object environment used to evaluate model reads at this
    /// state.
    pub fn environment(&self) -> &fsl_semantics::model::object_environment::ObjectEnvironment {
        &self.0.environment
    }
}

impl<'a> ModelSystem<'a> {
    /// Borrow an observation's admitted environment only when this runtime
    /// produced it. Each system constructs its own owner token; prepared model
    /// owners do not share it.
    #[implements("FR-940-AC-61")]
    pub fn observation_environment<'observation>(
        &self,
        observation: &'observation StateObservation,
    ) -> Option<&'observation fsl_semantics::model::object_environment::ObjectEnvironment> {
        self.admitted_state_observation(observation)
            .map(|observation| &observation.environment)
    }

    /// Lend the original typed observation to a checked state clause, only
    /// when this system built it.
    #[implements("FR-940-AC-61")]
    pub fn admitted_state_observation<'observation>(
        &self,
        observation: &'observation StateObservation,
    ) -> Option<&'observation fsl_semantics::model::observation::Observation> {
        std::sync::Arc::ptr_eq(&self.observation_owner, &observation.1).then_some(&observation.0)
    }

    /// The identity of the one domain package this system is over; `None`
    /// for a system over several selected models.
    pub fn model(&self) -> Option<&str> {
        self.over.as_deref()
    }

    /// The most candidates one expansion may generate.
    pub fn max_candidates(&self) -> u64 {
        self.limits.max_candidates
    }

    /// Borrow the first state actually generated for the protocol precheck.
    /// Ownership remains in this admitted ModelSystem until it is dropped or
    /// moved into the separate diagnostic phase. No native state, observation
    /// or reference provenance is reconstructed by subsequent consumers.
    #[implements("FR-226-AC-13")]
    pub(crate) fn precheck_observation(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&ModelSimState>, ExpansionFailure> {
        if let Some(first) = self.precheck_observation.get() {
            return Ok(first.as_ref());
        }
        let _generation = self
            .precheck_generation
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(first) = self.precheck_observation.get() {
            return Ok(first.as_ref());
        }
        let first = self.generated_initial().pull(ctx).transpose()?;
        Ok(self.precheck_observation.get_or_init(|| first).as_ref())
    }

    /// Complete this ORIGINAL first-state cache through its same native
    /// first-pull producer. A refusal returns its typed stop without publishing
    /// exhaustion; a successful None is genuine producer exhaustion only.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn prepare_precheck_state_with_constructor(
        &mut self,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
    ) -> Result<(), ExpansionFailure> {
        if self.precheck_observation.get().is_some() {
            return Ok(());
        }
        let first = self.first_initial_with_constructor(construct)?;
        self.precheck_observation = std::sync::OnceLock::from(first);
        Ok(())
    }

    /// Observe this actual original state with only its admitted producer
    /// custody. A raw/restored/mutably exposed state has no such custody and
    /// follows the original observer unchanged; equal state keys confer none.
    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn observation_of_state(
        &self,
        state: &ModelSimState,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<fsl_semantics::model::observation::Observation, AdmissionFailure> {
        match state.origin_custody() {
            Some((indices, writes)) => self
                .model
                .observation_with_origins_with_budget(
                    state.state(),
                    state_document(),
                    indices,
                    writes.map(AsRef::as_ref),
                    bounds,
                    storage,
                )
                .map_err(observation_failure),
            None => self
                .model
                .observation(state.state(), state_document(), bounds, storage),
        }
    }

    /// Only the exact retained precheck-state object may lend this prepared
    /// O. Equal keys do not transfer its authority. The first ordinary walker
    /// moves the original native result here; later consumers neither rebuild
    /// its model nor clone its environment. Failed synthesis stays typed.
    #[implements("FR-226-AC-13")]
    ///
    /// # Errors
    /// The kernel stop of building the observation under the caller's
    /// bounds; a stopped synthesis is not cached.
    pub(super) fn native_precheck_observation(
        &self,
        state: &ModelSimState,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        Option<&Result<fsl_semantics::model::observation::Observation, AdmissionFailure>>,
        fsl_foundation::stop_record::StopRecord,
    > {
        let Some(Some(original)) = self.precheck_observation.get() else {
            return Ok(None);
        };
        if !std::ptr::eq(original, state) {
            return Ok(None);
        }
        if let Some(cached) = self.precheck_native_observation.get() {
            return Ok(Some(cached));
        }
        // An observation installed over custody keeps the facts it was built
        // from; without custody the model's own facts cache holds them.
        let observed = match original.origin_custody() {
            Some((indices, writes)) => self
                .model
                .prepared_observation_with_origins_with_budget(
                    original.state(),
                    state_document(),
                    indices,
                    writes.map(AsRef::as_ref),
                    bounds,
                    storage,
                )
                .map(|(observation, facts)| {
                    let _ = self.precheck_native_facts.set(facts);
                    observation
                })
                .map_err(observation_failure),
            None => self.observation_of_state(original, bounds, storage),
        };
        let observed = match observed {
            Err(failure) => match failure.stop_record() {
                Some(record) => return Err(record),
                None => Err(failure),
            },
            observed => observed,
        };
        Ok(Some(
            self.precheck_native_observation.get_or_init(|| observed),
        ))
    }

    /// Complete only the original retained first-state observation during
    /// the by-move diagnostic continuation of this successfully built system.
    /// Existing O is reused; a failed ordinary initialization moves its exact
    /// native failure into the caller instead of cloning or resynthesizing it.
    /// An exhausted original state iterator needs no observation.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn prepare_native_precheck_observation_with_budget(
        &mut self,
        budget: &mut dyn super::DiagnosticValueAdmission,
    ) -> Result<(), fsl_semantics::model::observation::ObservationPreparationError> {
        use fsl_semantics::model::observation::ObservationPreparationError;
        if self
            .precheck_native_observation
            .get()
            .is_some_and(Result::is_err)
        {
            let Some(Err(original)) = self.precheck_native_observation.take() else {
                return Err(ObservationPreparationError::Native(
                    AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                        "diagnostic-observation",
                        "the-exclusive-native-failure-remains-in-its-original-cache",
                    )),
                ));
            };
            return Err(ObservationPreparationError::Native(original));
        }
        if self.precheck_native_observation.get().is_some() {
            return Ok(());
        }
        let Some(first) = self.precheck_observation.get() else {
            return Err(ObservationPreparationError::Native(
                AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-observation",
                    "the-original-protocol-first-state-was-prepared",
                )),
            ));
        };
        let Some(first) = first.as_ref() else {
            return Ok(());
        };
        // The field/index payloads were registered by setup before this
        // missing-O continuation shares their outgoing handles.
        let identity = super::state_document();
        let (mut observation, facts) = self.model.prepared_observation_with_budget(
            first.state(),
            identity,
            budget.bounds(),
            budget.storage(),
        )?;
        if let Some((indices, writes)) = first.origin_custody() {
            let rows = self.model.origin_shadow_rows_with_budget(
                first.state(),
                indices,
                writes.map(AsRef::as_ref),
                budget.bounds(),
                budget.storage(),
            )?;
            observation.environment = budget
                .construct_origin_delta(indices, rows)
                .map_err(|error| match error {
                    super::ModelKeyExpansionError::Key(super::ModelKeyError::Stopped(stop)) => {
                        ObservationPreparationError::Native(AdmissionFailure::Recorded(stop))
                    }
                    // The admission keeps its own first stop; this only unwinds.
                    _ => ObservationPreparationError::Native(AdmissionFailure::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "diagnostic-observation",
                            "the-origin-delta-construction-unwound",
                        ),
                    )),
                })?
                .install(observation.environment);
        }
        // Exclusive access plus the checked empty slot prevents a competing
        // initializer. Move the original product; no environment/value clone.
        self.precheck_native_facts = std::sync::OnceLock::from(facts);
        self.precheck_native_observation = std::sync::OnceLock::from(Ok(observation));
        Ok(())
    }

    /// Borrow the original first-state cache without initializing any native
    /// generator. Outer None is genuinely unprepared, not an exhausted state
    /// producer or an empty diagnostic relation. No observation is created.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn prepared_precheck_state(&self) -> Option<Option<&ModelSimState>> {
        self.precheck_observation.get().map(Option::as_ref)
    }

    /// Borrow only the original products already prepared by this system.
    /// Outer None means preparation has not produced the required context;
    /// Ok(None) means its original first-state generation exhausted empty.
    /// A failed native O retains its original admission record by borrow.
    /// This getter performs no initialization, generation, synthesis or copy.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(crate) fn prepared_precheck_context(
        &self,
    ) -> Option<
        Result<
            Option<(
                &ModelSimState,
                &fsl_semantics::model::observation::Observation,
            )>,
            &AdmissionFailure,
        >,
    > {
        let Some(state) = self.precheck_observation.get()?.as_ref() else {
            return Some(Ok(None));
        };
        Some(match self.precheck_native_observation.get()? {
            Ok(observation) => Ok(Some((state, observation))),
            Err(original) => Err(original),
        })
    }

    /// Borrow the exact facts owner paired with the retained native O.
    /// Paid construction moves this product before publishing O; ordinary O
    /// retains its original lower facts. Absence and native error stay typed.
    pub(crate) fn prepared_precheck_observation_facts(
        &self,
    ) -> Option<Result<&fsl_semantics::model::observation::ModelFacts, &AdmissionFailure>> {
        match self.precheck_native_facts.get() {
            Some(facts) => Some(Ok(facts)),
            None => self.model.prepared_observation_facts(),
        }
    }

    /// The initial states, in the order the system was given them, built
    /// under the bounds of `ctx` on the first call.
    pub fn initial_states(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<&[ModelSimState], ExpansionFailure> {
        if let Some(initial) = self.initial_all.get() {
            return Ok(initial);
        }
        let _initialization = self.initial_generation.lock().map_err(|_| stop(BROKEN))?;
        if let Some(initial) = self.initial_all.get() {
            return Ok(initial);
        }
        let mut initial = Vec::new();
        let mut generated = self.generated_initial();
        while let Some(state) = generated.pull(ctx).transpose()? {
            super::timed::initial_nested::funded(ctx, |policy| {
                super::key_budget::reserve(Some(policy), &mut initial, 1)
            })?;
            initial.push(state);
        }
        let _ = self.initial_all.set(initial);
        self.initial_all
            .get()
            .map(Vec::as_slice)
            .ok_or_else(|| stop(BROKEN))
    }

    /// The initial states, generated one at a time from the documents' states
    /// and the clock-count and presence-bit ranges, in the order
    /// [`Self::initial_states`] lists them. Each pull builds one state under
    /// the caller's context; no state past the last one pulled is built, so
    /// an exponential set is never held.
    #[implements("FR-126-AC-26", "FR-120-AC-37", "FR-752-AC-12")]
    pub fn generated_initial(&self) -> GeneratedInitial<'_, 'a> {
        let source = if self.initial_domain {
            InitialSource::Domain(super::initial_domain::states(self))
        } else {
            InitialSource::Staged(Box::new(super::generated(
                &self.initial_base,
                &self.initial_stages,
                #[cfg(feature = "test-support")]
                &self.generated_initial,
            )))
        };
        GeneratedInitial {
            source,
            #[cfg(feature = "test-support")]
            generated_initial: &self.generated_initial,
        }
    }

    #[cfg(feature = "test-support")]
    /// The number of model initial states the generator has delivered so
    /// far, counted as each one is produced.
    #[implements("FR-126-AC-26")]
    pub fn generated_initial_count(&self) -> u64 {
        self.generated_initial
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    pub(super) fn generated_initial_at(
        &self,
        index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionFailure> {
        let mut initial = self.generated_initial();
        for _ in 0..index {
            if initial.pull(ctx).transpose()?.is_none() {
                return Ok(None);
            }
        }
        initial.pull(ctx).transpose()
    }

    /// Admit model initial-state recipes without materializing a generated
    /// `ModelSimState` delivered past the distinct-root budget.
    #[implements("FR-126-AC-26", "FR-120-AC-37", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-126-AC-26", "FR-120-AC-37")]
    #[implements("FR-226-AC-9")]
    pub(crate) fn generated_initial_for_check<'s>(
        &'s self,
        max_states: usize,
        symmetry: Option<&'s crate::simulation::SymmetryGroup>,
    ) -> AdmittedInitials<'s, 'a> {
        self.generated_initial_for_check_with_identity(max_states, symmetry, identity_limits())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-26")]
    pub(crate) fn generated_initial_for_check_with_identity<'s>(
        &'s self,
        max_states: usize,
        symmetry: Option<&'s crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
    ) -> AdmittedInitials<'s, 'a> {
        self.generated_initial_for_search(max_states, symmetry, identity, None)
    }

    /// Before capacity, any projected recipe fits. At capacity only a
    /// duplicate fits. Re-project the prefix up to the first full index,
    /// never materializing a prior state or retaining a second key index.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn generated_initial_for_search<'s>(
        &'s self,
        max_states: usize,
        symmetry: Option<&'s crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
        observed_distinct: Option<&'s std::cell::Cell<usize>>,
    ) -> AdmittedInitials<'s, 'a> {
        let roots = match observed_distinct {
            Some(count) => RootIndex::Search(count),
            None => RootIndex::Resident(std::collections::BTreeSet::new()),
        };
        self.admitted_initials(max_states, symmetry, identity, roots)
    }

    /// Map each concrete root once, in input order. This pass precedes the
    /// spill index and cannot open storage. Compare prior recipe projections
    /// without replaying their materialization or charging extra candidates.
    #[implements("FR-126-AC-26")]
    pub fn initial_distinct_for_mapping(&self, max_states: usize) -> AdmittedInitials<'_, 'a> {
        self.admitted_initials(max_states, None, identity_limits(), RootIndex::Mapping(0))
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn admitted_initials<'s>(
        &'s self,
        max_states: usize,
        symmetry: Option<&'s crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
        roots: RootIndex<'s>,
    ) -> AdmittedInitials<'s, 'a> {
        AdmittedInitials {
            system: self,
            max_states,
            symmetry,
            identity,
            roots,
            initial: self.initial_projections(symmetry, identity),
            index: 0,
            full_prefix: None,
            done: false,
        }
    }

    /// Admit the projection at `index` against the root budget and build its
    /// state; `Ok(None)` for a mapping root already admitted.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn admit_initial<'s>(
        &'s self,
        admitted: &mut AdmittedInitials<'s, 'a>,
        index: usize,
        key: Vec<u8>,
        recipe: InitialRecipe<'s>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, InitialStateRefusal> {
        let max_states = admitted.max_states;
        let full = match &admitted.roots {
            RootIndex::Resident(keys) => keys.len() >= max_states,
            RootIndex::Search(count) => count.get() >= max_states,
            RootIndex::Mapping(count) => *count >= max_states,
        };
        let mut repeated = false;
        if let RootIndex::Resident(keys) = &admitted.roots {
            repeated = full && keys.contains(&key);
        } else if full || matches!(admitted.roots, RootIndex::Mapping(_)) {
            let prefix = if full {
                *admitted.full_prefix.get_or_insert(index)
            } else {
                index
            };
            let mut previous = self.initial_projections(admitted.symmetry, admitted.identity);
            for _ in 0..prefix {
                let Some(projection) = previous.pull(ctx) else {
                    break;
                };
                if projection?.0 == key {
                    repeated = true;
                    break;
                }
            }
        }
        if full && !repeated {
            return Err(InitialStateRefusal::OverBudget(max_states));
        }
        let state = match recipe {
            InitialRecipe::Domain(recipe) => recipe
                .materialize(ctx)
                .map_err(InitialStateRefusal::Expansion)?
                .ok_or_else(|| InitialStateRefusal::Expansion(stop(BROKEN)))?,
            InitialRecipe::Staged {
                base,
                factors,
                values,
            } => {
                let mut generated = base.clone_without_effect();
                for (factor, value) in factors.iter().zip(values) {
                    let value =
                        filament_exact::StorageBox::admitted(value, ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                InitialStateRefusal::Expansion(ExpansionFailure::from_stop(stop))
                            })?;
                    generated.write_field(
                        &factor.population,
                        &factor.object,
                        &self.initial_stages[factor.stage].field,
                        Some(value),
                    );
                }
                if cfg!(debug_assertions) {
                    // A debug-only self-check under the pulling route: its
                    // stop is the route's stop, and any other failure leaves
                    // no key to agree.
                    let raw_key = |state: &ModelSimState| match super::encode::bounded::model_bytes(
                        &self.model,
                        state.state(),
                        self.typing(),
                        admitted.identity,
                        ctx,
                    ) {
                        Ok(bytes) => Ok(Some(bytes)),
                        Err(super::ModelKeyError::Stopped(stopped)) => Err(
                            InitialStateRefusal::Expansion(ExpansionFailure::from(stopped)),
                        ),
                        Err(_) => Ok(None),
                    };
                    let comparison = match admitted.symmetry.filter(|group| !group.is_trivial()) {
                        Some(group) => match self.canonicalise_with_identity(
                            &generated,
                            group,
                            admitted.identity,
                            ctx.bounds(),
                            ctx.builder(),
                        ) {
                            Ok((canonical, _)) => raw_key(&canonical)?,
                            Err(super::ModelKeyExpansionError::Key(
                                super::ModelKeyError::Stopped(stopped),
                            )) => {
                                return Err(InitialStateRefusal::Expansion(ExpansionFailure::from(
                                    stopped,
                                )))
                            }
                            Err(super::ModelKeyExpansionError::Expansion(stopped)) => {
                                return Err(InitialStateRefusal::Expansion(stopped))
                            }
                            Err(super::ModelKeyExpansionError::Key(_)) => None,
                        },
                        _ => raw_key(&generated)?,
                    };
                    debug_assert_eq!(
                        comparison.as_ref(),
                        Some(&key),
                        "recipe projection key agrees"
                    );
                }
                generated
            }
        };
        #[cfg(feature = "test-support")]
        let _ = self.generated_initial.try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |count| Some(count.saturating_add(1)),
        );
        match &mut admitted.roots {
            RootIndex::Resident(keys) => {
                keys.insert(key);
            }
            RootIndex::Mapping(_) if repeated => return Ok(None),
            RootIndex::Mapping(count) => *count += 1,
            RootIndex::Search(_) => {}
        }
        Ok(Some(state))
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn initial_projections<'s>(
        &'s self,
        symmetry: Option<&'s crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
    ) -> InitialProjections<'s, 'a> {
        let source = if self.initial_domain {
            ProjectionSource::Domain(super::initial_domain::recipes(self))
        } else {
            ProjectionSource::Staged {
                base_index: 0,
                current: None,
            }
        };
        InitialProjections {
            system: self,
            symmetry,
            identity,
            source,
            done: false,
        }
    }

    /// The recipe plan of the base at `base_index`: one factor per holder of
    /// each stage; `Ok(None)` when a stage has no value.
    #[implements("FR-126-AC-26")]
    fn staged_plan(
        &self,
        base_index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Plan>, InitialStateRefusal> {
        let expansion = |error| InitialStateRefusal::Expansion(construction_stop(error));
        let base = &self.initial_base[base_index];
        let mut factors = Vec::new();
        let mut combinations = 1_u128;
        for (stage_index, stage) in self.initial_stages.iter().enumerate() {
            let holders: Vec<_> = base
                .state()
                .populations
                .iter()
                .flat_map(|(population, objects)| {
                    objects
                        .iter()
                        .filter(|(_, object)| object.type_identity == stage.type_key)
                        .map(move |(key, _)| (population.clone(), key.clone()))
                })
                .collect();
            if holders.is_empty() {
                continue;
            }
            let cardinality = stage.values.len(ctx).map_err(expansion)?;
            if cardinality == 0 {
                combinations = 0;
                continue;
            }
            for (population, object) in holders {
                factors.push(Factor {
                    stage: stage_index,
                    population,
                    object: object.to_string(),
                    cardinality,
                });
                combinations = combinations.saturating_mul(cardinality);
            }
        }
        if combinations == 0 {
            return Ok(None);
        }
        let mut strides = vec![1_u128; factors.len()];
        for index in (0..factors.len().saturating_sub(1)).rev() {
            strides[index] = strides[index + 1].saturating_mul(factors[index + 1].cardinality);
        }
        Ok(Some(Plan {
            base_index,
            factors: std::rc::Rc::new(factors),
            strides,
            combinations,
        }))
    }

    /// The next staged projection, preparing the next base's plan when the
    /// current one is exhausted.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn staged_projection<'s>(
        &'s self,
        base_index: &mut usize,
        current: &mut Option<(Plan, u128)>,
        symmetry: Option<&crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<(Vec<u8>, InitialRecipe<'s>)>, InitialStateRefusal> {
        let expansion = |error| InitialStateRefusal::Expansion(construction_stop(error));
        let exhausted = current
            .as_ref()
            .is_some_and(|(plan, next)| *next >= plan.combinations);
        if current.is_none() || exhausted {
            *current = None;
            loop {
                if *base_index >= self.initial_base.len() {
                    return Ok(None);
                }
                let plan_index = *base_index;
                *base_index += 1;
                if let Some(plan) = self.staged_plan(plan_index, ctx)? {
                    *current = Some((plan, 0));
                    break;
                }
            }
        }
        let Some((plan, index)) = current.as_mut() else {
            return Ok(None);
        };
        let mut values = Vec::new();
        values.try_reserve_exact(plan.factors.len()).map_err(|_| {
            InitialStateRefusal::Expansion(ExpansionFailure::allocation(
                plan.factors
                    .len()
                    .saturating_mul(std::mem::size_of::<Value>()),
            ))
        })?;
        for (factor, stride) in plan.factors.iter().zip(&plan.strides) {
            let digit = (*index / stride) % factor.cardinality;
            let stage = &self.initial_stages[factor.stage];
            let value = stage
                .values
                .nth(digit, ctx)
                .map_err(expansion)?
                .ok_or_else(|| InitialStateRefusal::Expansion(stop(BROKEN)))?;
            values.push(value);
        }
        *index += 1;
        let base = &self.initial_base[plan.base_index];
        let mut overrides = encode::InitialOverrides::new();
        for (factor, value) in plan.factors.iter().zip(&values) {
            if base
                .state()
                .populations
                .get(&factor.population)
                .is_some_and(|objects| objects.contains_key(factor.object.as_str()))
            {
                let value = value
                    .checked_copy(ctx.bounds())
                    .map_err(|stop| InitialStateRefusal::Expansion(ExpansionFailure::from(stop)))?;
                overrides
                    .entry(factor.population.clone())
                    .or_default()
                    .entry(factor.object.clone())
                    .or_default()
                    .insert(self.initial_stages[factor.stage].field.clone(), value);
            }
        }
        let key = self.initial_projection_key(base, &overrides, symmetry, identity, ctx)?;
        Ok(Some((
            key,
            InitialRecipe::Staged {
                base,
                factors: std::rc::Rc::clone(&plan.factors),
                values,
            },
        )))
    }

    #[implements("FR-126-AC-26", "FR-120-AC-37", "FR-259-AC-6", "FR-259-AC-7")]
    fn initial_projection_key(
        &self,
        base: &ModelSimState,
        overrides: &encode::InitialOverrides,
        symmetry: Option<&crate::simulation::SymmetryGroup>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, InitialStateRefusal> {
        let limits = identity;
        let funded = encode::Funded::new(ctx, Some(identity));
        let permutation = if let Some(group) = symmetry.filter(|group| !group.is_trivial()) {
            let limits = filament_canonical::Limits::new(identity.input_bytes);
            let mut placeholders = Vec::new();
            for class in &group.classes {
                let text = match encode::declaration_text(&class.population, limits) {
                    Ok(text) => text,
                    Err(error) => {
                        return Err(InitialStateRefusal::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity),
                        ));
                    }
                };
                let universes = self
                    .universes_of(&class.population, ctx.bounds(), ctx.builder())
                    .map_err(|stopped| {
                        InitialStateRefusal::Expansion(ExpansionFailure::from(stopped))
                    })?;
                placeholders.push((
                    universes,
                    &class.population,
                    &class.keys,
                    encode::Enc::Object(vec![
                        ("type", encode::Enc::text("symmetric")),
                        ("population", encode::Enc::text(text)),
                    ]),
                ));
            }
            let placeholder = |reference: &ObjectReference| {
                placeholders
                    .iter()
                    .find(|(universes, _, keys, _)| {
                        universes.contains(reference.universe())
                            && keys.iter().any(|key| key == reference.object().as_str())
                    })
                    .map(|(_, _, _, enc)| enc.clone())
            };
            let mut permutation = crate::simulation::Permutation::identity();
            for class in &group.classes {
                let objects = base.state().populations.get(&class.population);
                let mut sorted = Vec::with_capacity(class.keys.len());
                for key in &class.keys {
                    let Some(original) = objects.and_then(|objects| objects.get(key.as_str()))
                    else {
                        sorted.push((Vec::new(), key));
                        continue;
                    };
                    let bytes = encode::with_initial_object_enc(
                        (&self.model, original),
                        (&class.population, key),
                        self.typing(),
                        &placeholder,
                        (overrides, &Vec::new()),
                        &funded,
                        |record| {
                            filament_canonical::to_vec(record, limits).map_err(|error| {
                                fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity)
                                    .into()
                            })
                        },
                    )
                    .map_err(initial_key_refusal)?;
                    sorted.push((bytes, key));
                }
                sorted.sort_by(|left, right| left.0.cmp(&right.0));
                permutation.insert(
                    &class.population,
                    sorted
                        .into_iter()
                        .zip(&class.keys)
                        .map(|((_, from), to)| (from.clone(), to.clone())),
                );
            }
            permutation
        } else {
            crate::simulation::Permutation::identity()
        };
        let renaming: encode::InitialRenaming = permutation
            .maps()
            .iter()
            .map(|(population, mapping)| {
                let universes = self
                    .universes_of(population, ctx.bounds(), ctx.builder())
                    .map_err(|stopped| {
                        InitialStateRefusal::Expansion(ExpansionFailure::from(stopped))
                    })?;
                Ok((universes, mapping.clone()))
            })
            .collect::<Result<_, InitialStateRefusal>>()?;
        encode::with_initial_model_key(
            &self.model,
            base.state(),
            self.typing(),
            (overrides, &renaming),
            &funded,
            |tree| Ok(key::state_key(tree, limits)?.0),
        )
        .map_err(initial_key_refusal)
    }

    /// Evaluate `row` over `observed`, with `bindings` for
    /// its parameters (`self` first), under the caller's context.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when the evaluator
    /// faults.
    pub fn read_row(
        &self,
        row: &CheckedRow,
        observed: &StateObservation,
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<RowReading, ExpansionFailure> {
        let evaluation = self
            .evaluator()
            .evaluate_refinement_row(row, &observed.0.environment, bindings, ctx)
            .map_err(|_| stop(BROKEN))?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// Read an admitted package mapping expression against this system's
    /// generated observation, borrowing the already constructed model world.
    ///
    /// # Errors
    /// Returns the same evaluator invariant fault as [`Self::read_row`].
    pub fn read_package_refinement_row(
        &self,
        world: &fsl_package_read::BareWorld,
        expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        observed: &StateObservation,
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<RowReading, ExpansionFailure> {
        let evaluation = crate::value::evaluate_bare_refinement_row(
            world,
            expression,
            observed.environment(),
            bindings,
            ctx,
        )
        .map_err(|_| stop(BROKEN))?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// The synthesized observation of `state`, built once for every row read
    /// over it.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when `state` is not
    /// a state of this system; a kernel stop of the observation under `ctx`.
    pub fn observe(
        &self,
        state: &ModelState,
        ctx: &EvalContext<'_>,
    ) -> Result<StateObservation, ExpansionFailure> {
        self.observe_with_history(state, BTreeMap::new(), ctx)
    }

    /// [`Self::observe`], with the history values `history` a refinement
    /// keeps beside `state` (FR-138), by object and field name, which a row
    /// reads as it reads a field.
    ///
    /// # Errors
    ///
    /// As [`Self::observe`].
    #[implements("FR-940-AC-61")]
    pub fn observe_with_history(
        &self,
        state: &ModelState,
        history: BTreeMap<(ObjectReference, String), Value>,
        ctx: &EvalContext<'_>,
    ) -> Result<StateObservation, ExpansionFailure> {
        let mut observation = self
            .model
            .observation(state, state_document(), ctx.bounds(), ctx.builder())
            .map_err(|failure| match failure {
                AdmissionFailure::Stopped(stopped) => ExpansionFailure::from(stopped),
                AdmissionFailure::Recorded(record) => ExpansionFailure::from(record),
                _ => stop(BROKEN),
            })?;
        observation.environment = observation.environment.with_history(history);
        Ok(StateObservation(
            observation,
            self.observation_owner.clone(),
        ))
    }

    /// Evaluate the history update `row` of one step (FR-138): its reads of
    /// `self` and of the step's arguments observe `post`, and `pre(..)`
    /// operands observe `pre`. `bindings` fill the row's parameters, the
    /// receiver first, and the evaluation runs under the caller's context.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when the evaluator
    /// faults.
    pub fn read_history_update(
        &self,
        row: &CheckedRow,
        (pre, post): (&StateObservation, &StateObservation),
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<RowReading, ExpansionFailure> {
        let evaluation = self
            .evaluator()
            .evaluate_history_update(
                row,
                (&pre.0.environment, &post.0.environment),
                bindings,
                ctx,
            )
            .map_err(|_| stop(BROKEN))?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// Read an admitted history update with its original receiver and argument
    /// bindings. `input_slots` selects values from that receiver-first frame.
    ///
    /// # Errors
    /// Returns the same evaluator invariant fault as [`Self::read_history_update`].
    #[implements("FR-138-AC-3", "FR-138-AC-11")]
    pub fn read_package_history_update(
        &self,
        world: &fsl_package_read::BareWorld,
        expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        (pre, post): (&StateObservation, &StateObservation),
        bindings: &[Value],
        input_slots: &[usize],
        ctx: &mut EvalContext<'_>,
    ) -> Result<RowReading, ExpansionFailure> {
        let bindings = input_slots
            .iter()
            .map(|&slot| {
                bindings
                    .get(slot)
                    .ok_or_else(|| stop(BROKEN))?
                    .checked_copy(ctx.bounds())
                    .map_err(ExpansionFailure::from)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let evaluation = crate::value::evaluate_bare_history_update(
            world,
            expression,
            (pre.environment(), post.environment()),
            bindings,
            ctx,
        )
        .map_err(|_| stop(BROKEN))?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// FR-181's typed canonical bytes of `value`, which key a history value
    /// in a refinement's product (FR-142).
    ///
    /// # Errors
    ///
    /// [`fsl_foundation::diagnostic::EncodingRefusal`] when `value` has no encoding.
    pub fn value_key(
        &self,
        value: &Value,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        key::canonical_bytes(
            &encode::value_enc(value, self.typing()),
            self.identity_limits(),
        )
    }

    /// Whether the object type `concrete` is `ancestor` or a subtype of it;
    /// `false` when either is not a type of this system's model.
    ///
    /// # Errors
    ///
    /// The kernel stop of the comparison under `ctx`.
    pub fn type_conforms(
        &self,
        concrete: &DeclarationKey,
        ancestor: &DeclarationKey,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        match (
            self.model.type_identity(concrete),
            self.model.type_identity(ancestor),
        ) {
            (Some(concrete), Some(ancestor)) => {
                self.types
                    .conforms(&concrete, &ancestor, ctx.bounds(), ctx.builder())
            }
            _ => Ok(false),
        }
    }

    /// The admitted record, tuple, or union shape for a composite declaration.
    ///
    /// # Errors
    ///
    /// The kernel stop of the lookup under `ctx`.
    pub fn composite_shape(
        &self,
        key: &filament_exact::NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&filament_semantic_value::declaration::CompositeShape>, Stop> {
        Ok(self
            .types
            .composite(key, ctx.bounds(), ctx.builder())?
            .map(|declaration| declaration.shape()))
    }

    /// Every value of the finite domain of `value_type`, in FR-120's order,
    /// where a `Reference<T>` ranges over the members of `objects` whose type
    /// conforms to `T`.
    ///
    /// # Errors
    ///
    /// `MaxCandidates` when the domain is larger than this system's
    /// candidate bound, or `value_type` has no enumerable domain.
    ///
    /// A kernel stop while building a value under `ctx`.
    pub fn domain_values(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Value>, ExpansionFailure> {
        let domain = self.bounded_domain(value_type, objects, ctx)?;
        // The candidate ceiling already bounds the cardinality.
        let count = usize::try_from(domain.len()).map_err(|_| stop(BROKEN))?;
        let mut values = Vec::new();
        values.try_reserve_exact(count).map_err(|_| {
            ExpansionFailure::allocation(count.saturating_mul(std::mem::size_of::<Value>()))
        })?;
        for index in 0..domain.len() {
            let value = domain
                .nth(index, ctx)
                .map_err(super::clock_domain::construction_stop)?
                .ok_or_else(|| stop(BROKEN))?;
            values.push(value);
        }
        Ok(values)
    }

    pub(in crate::simulation) fn bounded_domain(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<BoundedDomain, ExpansionFailure> {
        let domain = self
            .domain_with_clocks(value_type, objects, ctx)?
            .ok_or_else(|| {
                exhausted(
                    ExpansionLimit::MaxCandidates,
                    self.limits.max_candidates,
                    self.limits.max_candidates.saturating_add(1),
                )
            })?;
        let cardinality = domain
            .len(ctx)
            .map_err(super::clock_domain::construction_stop)?;
        if cardinality > u128::from(self.limits.max_candidates) {
            return Err(exhausted(
                ExpansionLimit::MaxCandidates,
                self.limits.max_candidates,
                u64::try_from(cardinality).unwrap_or(u64::MAX),
            ));
        }
        Ok(BoundedDomain {
            domain,
            cardinality,
        })
    }

    /// FR-101's canonical key of `state`, for a state built outside this system's expansion
    /// (a mapped abstract state).
    ///
    /// # Errors
    ///
    /// [`crate::simulation::StateKeyError`] when the key has no RFC 8785
    /// encoding, or the kernel stops its encoding under `ctx`.
    #[implements("FR-140-AC-1", "FR-101-AC-2")]
    pub fn state_key_of(
        &self,
        state: &ModelState,
        ctx: &EvalContext<'_>,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), crate::simulation::StateKeyError> {
        self.encode_state_key(state, identity_limits(), ctx)
            .map(|key| (key.as_bytes().to_vec(), key))
    }

    /// The reference to the object `object` of the type `type_key`.
    ///
    /// # Errors
    ///
    /// As [`fsl_semantics::model::state::StateModel::object_reference`].
    pub fn object_reference(
        &self,
        type_key: &DeclarationKey,
        object: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<ObjectReference, AdmissionFailure> {
        self.model
            .object_reference(type_key, object, ctx.bounds(), ctx.builder())
    }

    /// The fields of the object type `type_key`, in its effective attribute
    /// order; `None` when this system's model does not declare the type.
    pub fn fields_of(&self, type_key: &DeclarationKey) -> Option<&[StateField]> {
        self.fields.get(type_key).map(|fields| fields.as_slice())
    }

    /// The declaration key of the type of `reference`, when this system's
    /// model declares it.
    pub fn type_key_of(&self, reference: &ObjectReference) -> Option<&DeclarationKey> {
        self.model.type_key(reference.object_type().clone())
    }
}

/// An initial projection key's refusal under its route: a kernel stop stays
/// a stop, an encoding refusal keeps its kind.
fn initial_key_refusal(error: super::ModelKeyError) -> InitialStateRefusal {
    match error {
        super::ModelKeyError::Stopped(stopped) => {
            InitialStateRefusal::Expansion(ExpansionFailure::Stopped(stopped))
        }
        super::ModelKeyError::Encoding(refusal) => InitialStateRefusal::Encoding(refusal),
        super::ModelKeyError::KernelFailure(failure) => {
            InitialStateRefusal::Expansion(ExpansionFailure::from_stop(failure.0))
        }
        _ => InitialStateRefusal::Expansion(stop(BROKEN)),
    }
}

/// Read a row evaluation's outcome.
///
/// A cancelled evaluation is an error, never a reading.
///
/// A `match` over [`FamilyOutcome`] would have to name its probe-only
/// variant (FR-063), so the two real arms are tested in turn.
fn reading(
    outcome: FamilyOutcome<Value>,
    location: Option<&filament_semantic_value::location::ExpressionLocation>,
) -> Result<RowReading, ExpansionFailure> {
    match outcome {
        FamilyOutcome::Evaluated(kernel) => Ok(match kernel {
            Outcome::Completed(value) => RowReading::Value(value),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(undefined))) => {
                RowReading::Undefined(UndefinedCause::Kernel(undefined))
            }
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))) => {
                RowReading::Undetermined(ClauseOutcome::KernelRefused(refusal))
            }
            // A cancellation is never a reading: it ends the walk with the
            // cause observed.
            Outcome::Stopped(stop @ Stop::Cancelled { .. }) => {
                return Err(ExpansionFailure::from_stop(stop))
            }
            Outcome::Stopped(stop) => {
                RowReading::Undetermined(ClauseOutcome::from_kernel_stop(stop, location.cloned()))
            }
        }),
        FamilyOutcome::FamilyEvaluated(family) => Ok(match family {
            FamilyResult::Refused(cause) => {
                RowReading::Undetermined(ClauseOutcome::family_refusal(cause.as_ref(), location))
            }
            FamilyResult::Undefined(cause) => {
                RowReading::Undefined(UndefinedCause::Family(cause.undefined_record()))
            }
            FamilyResult::Incomplete(cause) => {
                RowReading::Undetermined(ClauseOutcome::FamilyIncomplete(Box::new(
                    crate::semantic_incomplete::snapshot(cause),
                )))
            }
        }),
        #[cfg(seam_probe)]
        FamilyOutcome::__SeamProbe => Err(stop(BROKEN)),
    }
}

impl<'a> ModelSystem<'a> {
    /// This system with `states` as its initial states, in the order given,
    /// each anchored as its paired anchor says. A refinement whose abstract
    /// subject names no initial snapshots builds its abstract system this
    /// way, from the states its mapping gives the concrete initial states
    /// (FSL FR-630 "Request item"), not from snapshot documents. The admitted
    /// member types are read from these states, as for snapshot documents.
    ///
    /// # Errors
    ///
    /// As [`Self::new`] for an initial record with no reference.
    #[implements("FR-125-AC-9", "FR-125-AC-23")]
    #[implements("FR-226-AC-13")]
    pub fn with_initial_states(
        mut self,
        states: impl IntoIterator<
            Item = (
                ModelState,
                fsl_semantics::model::observation::SelectedAnchor,
            ),
        >,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        self.initial_base = states
            .into_iter()
            .map(|(state, anchor)| ModelSimState::anchored(state, anchor))
            .collect();
        let (admitted_types, split_identities) = admitted_types(
            &self.model,
            &self.universes,
            &self.initial_base,
            ctx.bounds(),
            ctx.builder(),
        )?;
        // Replacing the root population invalidates bindings to the old admission.
        self.prepared_model_facts = None;
        self.observation_owner = std::sync::Arc::new(());
        // The packed layouts embed the previous admission owner. Rebuild
        // both row and reconstruction layouts for the replacement roots.
        self.packed_layout = std::sync::OnceLock::new();
        self.reconstruction_layout = std::sync::OnceLock::new();
        for state in &mut self.initial_base {
            state.bind_initial_owner(&self.observation_owner);
        }
        self.admitted_types = admitted_types;
        self.split_identities = split_identities;
        if !self.split_identities.is_empty() {
            self.reference_bindings = super::ReferenceBindings::default();
        }
        self.initial_stages.clear();
        self.initial_all = std::sync::OnceLock::new();
        self.precheck_observation = std::sync::OnceLock::new();
        self.precheck_native_observation = std::sync::OnceLock::new();
        self.precheck_native_facts = std::sync::OnceLock::new();
        Ok(self)
    }
}

impl<'a> ModelSystem<'a> {
    /// Every state that agrees with `visible` and gives each open `slot`
    /// (population, object key, field) a value of its field's type, and
    /// whose invariants and unit bounds all hold (FSL FR-630 "Request item":
    /// hidden fields range over the values the abstract model's initial
    /// constraint admits). An absent `?` field is one of the values. The
    /// result is empty when no assignment satisfies the constraint.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when a slot names no object or field of this
    /// system, a field's type is not enumerable, the assignments exceed
    /// the remaining `budget` of assignments (the caller's `max_candidates`,
    /// shared by every call of one opening), or an evaluation stops.
    pub fn complete_open_fields(
        &self,
        visible: &ModelState,
        anchor: &fsl_semantics::model::observation::SelectedAnchor,
        slots: &[(DeclarationKey, String, DeclarationKey)],
        budget: &mut u128,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelState>, ExpansionFailure> {
        let mut references = Vec::new();
        for objects in visible.populations.values() {
            for (key, object) in objects.iter() {
                references.push(
                    self.object_reference(&object.type_identity, key, ctx)
                        .map_err(|failure| match failure {
                            AdmissionFailure::Stopped(stopped) => ExpansionFailure::from(stopped),
                            AdmissionFailure::Recorded(record) => ExpansionFailure::from(record),
                            _ => stop(BROKEN),
                        })?,
                );
            }
        }
        let mut domains = Vec::new();
        for (population, key, field) in slots {
            let object = visible
                .populations
                .get(population)
                .and_then(|objects| objects.get(key.as_str()))
                .ok_or_else(|| stop(BROKEN))?;
            let declared = self
                .fields
                .get(&object.type_identity)
                .and_then(|fields| fields.iter().find(|declared| declared.key == *field))
                .ok_or_else(|| stop(BROKEN))?;
            let domain = self
                .domain_with_clocks(&declared.value_type, &references, ctx)?
                .ok_or_else(|| {
                    exhausted(
                        ExpansionLimit::MaxCandidates,
                        u64::try_from(*budget).unwrap_or(u64::MAX),
                        u64::try_from(*budget).unwrap_or(u64::MAX).saturating_add(1),
                    )
                })?;
            domains.push((domain, declared.optional));
        }
        let radices = domains
            .iter()
            .map(|(domain, optional)| {
                domain
                    .len(ctx)
                    .map(|len| len.saturating_add(u128::from(*optional)))
                    .map_err(super::clock_domain::construction_stop)
            })
            .collect::<Result<Vec<u128>, _>>()?;
        let total = radices
            .iter()
            .try_fold(1u128, |total, radix| total.checked_mul(*radix));
        match total {
            Some(total) if total <= *budget => *budget -= total,
            _ => {
                return Err(exhausted(
                    ExpansionLimit::MaxCandidates,
                    u64::try_from(*budget).unwrap_or(u64::MAX),
                    total.map_or(u64::MAX, |needed| u64::try_from(needed).unwrap_or(u64::MAX)),
                ));
            }
        }
        let mut completed = Vec::new();
        let mut assignments = Odometer::new(radices);
        while let Some(digits) = assignments.next_digits() {
            let mut state = visible.clone();
            for (((population, key, field), (domain, optional)), digit) in
                slots.iter().zip(&domains).zip(&digits)
            {
                let object = state
                    .object_mut(population, key)
                    .ok_or_else(|| stop(BROKEN))?;
                // With an optional field, digit 0 is the absent value.
                let index = if *optional {
                    match digit.checked_sub(1) {
                        Some(index) => index,
                        None => {
                            object.fields.remove(field);
                            continue;
                        }
                    }
                } else {
                    *digit
                };
                let value = domain
                    .nth(index, ctx)
                    .map_err(super::clock_domain::construction_stop)?
                    .ok_or_else(|| stop(BROKEN))?;
                let value =
                    filament_exact::StorageBox::admitted(value, ctx.bounds(), ctx.builder())?;
                object.fields.insert(field.clone(), value);
            }
            let candidate = ModelSimState::anchored(state, anchor.clone());
            if self.invariant_findings_at(&candidate, ctx)?.is_empty() {
                let mut state = candidate.into_state();
                // Evaluation uses the native ClockReference value, while
                // completed ModelState data exposes Reference<Clock> as the
                // ordinary reference value expected by callers.
                for (population, key, field) in slots {
                    let Some(value) = state
                        .object_mut(population, key)
                        .and_then(|object| object.fields.get_mut(field))
                    else {
                        continue;
                    };
                    if let Value::ClockReference(clock_reference) = &**value {
                        let reference =
                            super::domain::clock_reference_as_object(clock_reference, ctx)
                                .map_err(super::clock_domain::construction_stop)?
                                .ok_or_else(|| stop(BROKEN))?;
                        *value = filament_exact::StorageBox::admitted(
                            Value::Reference(reference),
                            ctx.bounds(),
                            ctx.builder(),
                        )?;
                    }
                }
                completed.push(state);
            }
        }
        Ok(completed)
    }
}
