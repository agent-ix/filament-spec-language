// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 "Subjects and pre-check" and FR-145 "Systems": the two
//! `ModelSystem`s admitted independently for producer exploration.
//!
//! The concrete system is over the refinement's concrete model, with the
//! concrete subject's request. The abstract system is over its abstract model
//! with the abstract subject's initial snapshots and the derived universes:
//! each abstract population's universe is the concrete universe of its
//! source population (ADR-020 RM-2).

use crate::model_check::refinement_protocol_system::AbstractProtocolSystem;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::{
    ExpansionFailure, InitialStateRefusal, InitialStream, StateKeyError, SubjectSystem,
};
use fsl_replay_base::refinement::read::vocabulary::{RefinementRead, RefinementWorld};
use fsl_replay_base::refinement::vocabulary::{
    AbstractInitial, RefinementSystemsData, SubjectRefusal,
};
use fsl_semantics::check::AbstractSide;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::{observation::SelectedAnchor, state::ModelState};
use ix_trace_rs::implements;

use super::history::initial_history;
use super::map::{map_state, subject_models};

/// The admitted model pair and optional abstract protocol system for a refinement run.
pub type RefinementSystems<'a> = RefinementSystemsData<'a, AbstractProtocolSystem<'a>>;

/// Build both systems of `refinement`: the concrete one from `concrete`, the
/// abstract one over `abstract_package` from `abstract_initial` and the
/// derived universes.
///
/// # Errors
///
/// [`SubjectRefusal`] when a system does not admit, a universe cannot be
/// derived or the concrete subject is a protocol.
pub fn open_systems<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: impl Into<AbstractInitial>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial.into(),
        false,
        None,
        ctx,
    )
}

/// A system admission failure as the subject's refusal; a stop stays a stop.
fn admit(failure: AdmissionFailure) -> SubjectRefusal {
    match failure {
        AdmissionFailure::Stopped(stop) => {
            SubjectRefusal::Stopped(ExpansionFailure::from_stop(stop))
        }
        AdmissionFailure::Recorded(record) => SubjectRefusal::Stopped(record.into()),
        other => SubjectRefusal::Admission(Box::new(other)),
    }
}

/// The initial states of a concrete system as a stream of refusable states.
struct Refusable<S>(S);

impl<S: InitialStream<ModelSimState, ExpansionFailure>>
    InitialStream<ModelSimState, InitialStateRefusal> for Refusable<S>
{
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ModelSimState, InitialStateRefusal>> {
        self.0
            .next_with(ctx)
            .map(|state| state.map_err(InitialStateRefusal::Expansion))
    }
}

/// Give each mapped abstract population its checked concrete source's universe.
///
/// # Errors
/// [`SubjectRefusal::NoUniverse`] when a mapped concrete population has no
/// universe in the admitted subject.
pub fn abstract_universes(
    refinement: &dyn RefinementRead,
    concrete: &[PopulationUniverse],
) -> Result<Vec<PopulationUniverse>, SubjectRefusal> {
    super::read::population_mappings(refinement)
        .map(|row| {
            concrete
                .iter()
                .find(|universe| &universe.population == row.concrete_population())
                .map(|universe| PopulationUniverse {
                    population: row.abstract_population().clone(),
                    keys: universe.keys.clone(),
                })
                .ok_or(SubjectRefusal::NoUniverse)
        })
        .collect()
}

#[implements("FR-940-AC-61")]
/// Open the concrete and abstract model systems for one refinement subject.
pub fn open_systems_inner<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    allow_protocol: bool,
    initial_limits: Option<(usize, Option<u64>)>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if !allow_protocol && super::read::concrete_protocol(refinement).is_some() {
        return Err(SubjectRefusal::ProtocolSubject);
    }
    if !allow_protocol && !matches!(super::read::abstract_side(refinement), AbstractSide::Model) {
        return Err(SubjectRefusal::ProtocolAbstractSide);
    }
    let (concrete_model, abstract_model) =
        subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
    let universes = abstract_universes(refinement, &concrete.universes)?;
    let mut concrete_request = concrete.clone();
    concrete_request
        .input
        .prepare_normalized_models(
            concrete.packages,
            concrete.limits.normalization,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(admit)?;
    let concrete = &concrete_request;
    let (snapshots, mapped) = match abstract_initial {
        AbstractInitial::Snapshots(snapshots) => (snapshots, false),
        AbstractInitial::Mapped => (Vec::new(), true),
    };
    let mut abstract_input = match abstract_package.source_package() {
        Some(package) => ModelCheckInput::source(package),
        None => abstract_package
            .package_model_input()
            .ok_or(SubjectRefusal::NoModels)?
            .input(),
    };
    let same_source = concrete
        .input
        .reference_source_owner()
        .zip(abstract_input.reference_source_owner())
        .is_some_and(|(concrete, abstract_owner)| std::ptr::eq(concrete, abstract_owner));
    let same_package = concrete
        .input
        .package_owner()
        .zip(abstract_input.package_owner())
        .is_some_and(|(concrete, abstract_owner)| std::ptr::eq(concrete, abstract_owner));
    if same_source || same_package {
        abstract_input = concrete.input.clone();
    } else if let Some((budget, identity)) = concrete.input.reference_budget() {
        // A foreign declaration owner keeps its own semantic tables and
        // normalization. Only the invocation's resource policy is shared.
        abstract_input =
            abstract_input.with_reference_budget(std::sync::Arc::clone(budget), identity);
    }
    let abstract_request = ModelSimulationRequest {
        input: abstract_input,
        packages: concrete.packages,
        snapshots: concrete.snapshots,
        initial: snapshots,
        universes,
        limits: concrete.limits,
    };
    let concrete_system =
        ModelSystem::over_model(concrete.clone(), concrete_model, ctx).map_err(admit)?;
    let mut abstract_system =
        ModelSystem::over_model(abstract_request.clone(), abstract_model, ctx).map_err(admit)?;
    if mapped {
        let images = mapped_initial(
            refinement,
            &concrete_system,
            &abstract_system,
            initial_limits,
            ctx,
        )?;
        abstract_system = abstract_system
            .with_initial_states(images, ctx)
            .map_err(admit)?;
    }
    Ok(RefinementSystems {
        concrete: concrete_system,
        abstract_system,
        abstract_request,
        abstract_model: abstract_model.to_owned(),
        concrete_protocol: None,
        abstract_protocol: None,
    })
}

/// FSL FR-630 "Request item": the abstract states the mapping gives each
/// concrete initial state, anchored as that state is. A state the mapping
/// does not determine gives none here: the initial check names its failure
/// from the same mapping. The abstract fields the mapping leaves open range
/// over the values the abstract model's invariants admit, so one concrete
/// state can give several abstract states, and none when the image violates
/// the abstract constraint (the initial check then refutes at position 0).
#[implements("FR-126-AC-26", "FR-126-AC-34")]
fn mapped_initial(
    refinement: &dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    initial_limits: Option<(usize, Option<u64>)>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<(ModelState, SelectedAnchor)>, SubjectRefusal> {
    let mut images = Vec::new();
    let mut admitted_roots =
        matches!(initial_limits, Some((_, None))).then(std::collections::BTreeSet::new);
    // One budget for every concrete initial state: the total of assignments.
    let mut budget = u128::from(abstract_system.max_candidates());
    let mut initial_states: Box<dyn InitialStream<ModelSimState, InitialStateRefusal> + '_> =
        match initial_limits {
            Some((limit, Some(_))) => Box::new(concrete.initial_distinct_for_mapping(limit)),
            Some((limit, None)) => Box::new(concrete.initial_for_check(limit)),
            None => Box::new(Refusable(concrete.generated_initial())),
        };
    while let Some(initial) = initial_states.next_with(ctx) {
        let initial = match initial {
            Ok(initial) => initial,
            Err(InitialStateRefusal::OverBudget(limit)) => {
                return Err(SubjectRefusal::InitialStateLimit(limit));
            }
            Err(InitialStateRefusal::Encoding(_)) => {
                return Err(SubjectRefusal::InitialEncoding);
            }
            Err(InitialStateRefusal::Expansion(stop)) => {
                return Err(SubjectRefusal::Stopped(stop));
            }
            Err(InitialStateRefusal::Construction(fault)) => {
                return Err(SubjectRefusal::InitialConstruction(fault));
            }
        };
        if let Some(admitted_roots) = &mut admitted_roots {
            let (key, _) = concrete
                .state_key(
                    &initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                )
                .map_err(|error| match error {
                    StateKeyError::Encoding(_) => SubjectRefusal::InitialEncoding,
                    StateKeyError::Stopped(stop) => SubjectRefusal::Stopped(stop.into()),
                    StateKeyError::NotAStop(failure) => {
                        SubjectRefusal::Stopped(super::super::state_key_failure(failure))
                    }
                })?;
            if !admitted_roots.insert(key) {
                continue;
            }
        }
        let history = initial_history(refinement, concrete, initial.state(), ctx)
            .map_err(|stop| SubjectRefusal::Stopped(ExpansionFailure::from_stop(stop)))?;
        let mapped = match map_state(
            refinement,
            concrete,
            abstract_system,
            initial.state(),
            &history,
            ctx,
        ) {
            Ok(Ok(mapped)) => mapped,
            Ok(Err(_)) => continue,
            Err(stop) => return Err(SubjectRefusal::Stopped(stop)),
        };
        let slots: Vec<_> = mapped
            .hidden
            .iter()
            .map(|slot| {
                (
                    slot.object.population.clone(),
                    slot.object.key.clone(),
                    slot.field.clone(),
                )
            })
            .collect();
        let anchor = initial.required_anchor().map_err(SubjectRefusal::Stopped)?;
        let states = abstract_system
            .complete_open_fields(&mapped.visible, anchor, &slots, &mut budget, ctx)
            .map_err(SubjectRefusal::Stopped)?;
        images.extend(states.into_iter().map(|state| (state, anchor.clone())));
    }
    Ok(images)
}
