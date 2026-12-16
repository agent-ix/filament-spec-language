// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 "Subjects and pre-check" and FR-145 "Systems": the two
//! `ModelSystem`s admitted independently for producer exploration.
//!
//! The concrete system is over the refinement's concrete model, with the
//! concrete subject's request. The abstract system is over its abstract model
//! with the abstract subject's initial snapshots and the derived universes:
//! each abstract population's universe is the concrete universe of its
//! source population (ADR-020 RM-2).

#[cfg(feature = "test-support")]
use fsl_eval::model_subject::{CapacityBinding, ModelInstance, RoleBinding};
use fsl_eval::model_subject::{ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::Capacities;
#[cfg(feature = "test-support")]
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_eval::simulation::{ExpansionStop, InitialStateRefusal, SubjectSystem};
use fsl_replay_base::refinement::read::vocabulary::{RefinementRead, RefinementWorld};
use fsl_replay_base::refinement::vocabulary::ProtocolBindingData;
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;

use fsl_semantics::model::observation::SelectedAnchor;
use fsl_semantics::model::state::ModelState;

use super::history::initial_history;
use super::map::{map_state, subject_models};

pub(super) use fsl_replay_base::refinement::vocabulary::{
    AbstractInitial, ProtocolSystemsRefusal, SubjectRefusal,
};
/// The admitted model pair and optional abstract protocol system for a refinement run.
pub type RefinementSystems<'a> = fsl_replay_base::refinement::vocabulary::RefinementSystemsData<
    'a,
    super::protocol_system::AbstractProtocolSystem<'a>,
>;

/// Select the source route's abstract protocol dependency from the source
/// refinement and visit that world without using the certificate reader's
/// package-derived selection.
#[allow(
    clippy::result_large_err,
    reason = "ProtocolSystemsRefusal preserves the full protocol admission cause"
)]
#[implements("FR-630-AC-13")]
pub fn with_source_abstract_world<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    root: &dyn RefinementWorld,
    visit: impl FnOnce(&dyn RefinementWorld) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    let AbstractSide::Protocol {
        dependency: Some(identity),
        ..
    } = refinement.abstract_side()
    else {
        return Ok(visit(root));
    };
    let package = concrete
        .input
        .reference_source_owner()
        .or_else(|| root.source_package())
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
    let dependency = package
        .dependencies()
        .get(identity)
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
    Ok(visit(dependency.as_ref()))
}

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
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial.into(),
        false,
        None,
    )
}

/// Open a refinement for explicit-state checking and bound the mapped
/// initial-state construction by the concrete state budget.
///
/// # Errors
///
/// As [`open_systems`], plus an initial state limit or encoding refusal.
pub fn open_systems_with_initial_limit<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    max_states: usize,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        false,
        Some((max_states, None)),
    )
}

/// Build model mapping systems and the abstract protocol system selected by
/// the admitted refinement. The request supplies its `over` binding and the
/// capacity binding of the clause's symbolic capacities (FSpec FR-785); the
/// clause, roles and resolved default memory come from the checked package.
///
/// # Errors
///
/// [`ProtocolSystemsRefusal::Subject`] as [`open_systems`];
/// [`ProtocolSystemsRefusal::Capacity`] for a refused capacity binding, and
/// [`ProtocolSystemsRefusal::UnboundCapacity`] for a capacity name it leaves
/// unbound, before the protocol system is built.
#[cfg(feature = "test-support")]
pub fn open_protocol_systems<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: impl Into<AbstractInitial>,
    over: ModelInstance,
    capacities: &[CapacityBinding],
) -> Result<RefinementSystems<'a>, ProtocolSystemsRefusal> {
    open_protocol_systems_with_initial_limit(
        refinement,
        concrete,
        abstract_package,
        abstract_initial.into(),
        over,
        capacities,
        None,
    )
}

/// Open a protocol refinement with the optional explicit-state budget for
/// mapped initial-state construction.
///
/// # Errors
///
/// As [`open_protocol_systems`], plus an initial state limit or encoding refusal.
#[allow(
    clippy::result_large_err,
    reason = "ProtocolSystemsRefusal preserves the full protocol admission cause"
)]
#[cfg(feature = "test-support")]
pub(super) fn open_protocol_systems_with_initial_limit<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    over: ModelInstance,
    capacities: &[CapacityBinding],
    max_states: Option<usize>,
) -> Result<RefinementSystems<'a>, ProtocolSystemsRefusal> {
    let mapped = matches!(abstract_initial, AbstractInitial::Mapped);
    let mut systems = open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        true,
        max_states.map(|count| (count, None)),
    )?;
    let AbstractSide::Protocol { clause, .. } = super::read::abstract_side(refinement) else {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    };
    let protocol = abstract_package
        .source_package()
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?
        .checked()
        .protocol(clause)
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
    let roles = protocol
        .roles()
        .iter()
        .filter(|role| !role.replicated())
        .map(|role| {
            role.model_selection()
                .or_else(|| {
                    role.context()
                        .as_ref()
                        .map(|context| context.original().package())
                })
                .map(|model| RoleBinding {
                    role: role.name().to_owned(),
                    model: model.to_owned(),
                })
                .ok_or(SubjectRefusal::ProtocolAbstractSide)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let admitted =
        Capacities::admit(protocol, capacities).map_err(ProtocolSystemsRefusal::Capacity)?;
    if !admitted.unbound().is_empty() {
        return Err(ProtocolSystemsRefusal::UnboundCapacity(
            admitted.unbound().to_vec(),
        ));
    }
    let memory = ResolvedMemory::resolve(protocol, &[]).map_err(|cause| {
        ProtocolSystemsRefusal::Protocol(fsl_eval::simulation::protocol::ProtocolRefusal::Memory(
            cause,
        ))
    })?;
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: systems.abstract_request.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: clause.clone(),
        over,
        roles,
        capacities: capacities.to_vec(),
        memory,
    };
    let model = ModelSystem::over_model(systems.abstract_request.clone(), &systems.abstract_model)
        .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
    let model = if mapped {
        let initial = systems
            .abstract_system
            .initial_states()
            .map_err(SubjectRefusal::Stopped)?
            .iter()
            .map(|state| Ok((state.state().clone(), state.required_anchor()?.clone())))
            .collect::<Result<Vec<_>, ExpansionStop>>()
            .map_err(SubjectRefusal::Stopped)?;
        model
            .with_initial_states(initial)
            .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?
    } else {
        model
    };
    let protocol_system = super::protocol_system::AbstractProtocolSystem::new(model, &subject)
        .map_err(ProtocolSystemsRefusal::Protocol)?;
    systems.abstract_protocol = Some(protocol_system);
    Ok(systems)
}

/// Keep the admitted protocol subject alive throughout checking, replay or output.
#[allow(
    clippy::result_large_err,
    reason = "ProtocolSystemsRefusal preserves the full protocol admission cause"
)]
#[allow(
    clippy::too_many_arguments,
    reason = "the visitor needs each admitted system, binding, state bound, and result callback"
)]
#[implements("FR-630-AC-12", "FR-630-AC-13")]
fn with_protocol_systems_with_initial_limit<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    binding: &ProtocolBindingData,
    initial_limits: Option<(usize, Option<u64>)>,
    visit: impl FnOnce(RefinementSystems<'_>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    let capacities = &binding.capacities;
    let mapped = matches!(abstract_initial, AbstractInitial::Mapped);
    let mut systems = open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        true,
        initial_limits,
    )?;
    let AbstractSide::Protocol { clause, .. } = super::read::abstract_side(refinement) else {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    };
    let input = &systems.abstract_request.input;
    let definition = input
        .protocol_definition(clause)
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
    let admitted = Capacities::admit_definition(&definition, capacities)
        .map_err(ProtocolSystemsRefusal::Protocol)?;
    if !admitted.unbound().is_empty() {
        return Err(ProtocolSystemsRefusal::UnboundCapacity(
            admitted.unbound().to_vec(),
        ));
    }
    if let fsl_eval::simulation::model::ProtocolDefinition::Package(form) = definition {
        if !form.protocol.requirements().is_empty() {
            return Err(SubjectRefusal::ProtocolAbstractSide.into());
        }
        if let fsl_replay_base::refinement::read::vocabulary::RefinementMemberView::Package(owner) =
            refinement.member_view()
        {
            let selected = match owner.protocol {
                Some(filament_contract_model::RefinementKey::Local(node)) => node,
                Some(filament_contract_model::RefinementKey::External(key)) => {
                    if input.admitted_package().map(|package| package.name())
                        != Some(key.package.as_ref())
                    {
                        return Err(SubjectRefusal::ProtocolAbstractSide.into());
                    }
                    &key.node
                }
                None => return Err(SubjectRefusal::ProtocolAbstractSide.into()),
            };
            if form.protocol.clause() != selected {
                return Err(SubjectRefusal::ProtocolAbstractSide.into());
            }
        }
    }
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: systems.abstract_request.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: clause.clone(),
        over: binding.over.clone(),
        roles: binding.roles.clone(),
        capacities: capacities.to_vec(),
        memory: binding.memory.clone(),
    };
    let model = ModelSystem::over_model(subject.model.simulation.clone(), &systems.abstract_model)
        .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
    let model = if mapped {
        let initial = systems
            .abstract_system
            .initial_states()
            .map_err(SubjectRefusal::Stopped)?
            .iter()
            .map(|state| Ok((state.state().clone(), state.required_anchor()?.clone())))
            .collect::<Result<Vec<_>, ExpansionStop>>()
            .map_err(SubjectRefusal::Stopped)?;
        model
            .with_initial_states(initial)
            .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?
    } else {
        model
    };
    systems.abstract_protocol = Some(
        if abstract_package.source_package().is_some() {
            super::protocol_system::AbstractProtocolSystem::new(model, &subject)
        } else {
            super::protocol_system::AbstractProtocolSystem::new_package(model, &subject)
        }
        .map_err(ProtocolSystemsRefusal::Protocol)?,
    );
    Ok(visit(systems))
}

/// Bind each selected protocol to its own checked declaration and keep any
/// borrowed package program alive until exploration or output finishes.
/// The initial limits pair the state count with the producer's optional
/// resident ceiling. Independent reopening supplies no producer ceiling.
#[implements("FR-136-AC-15", "FR-940-AC-81")]
#[implements("FR-126-AC-34")]
pub fn with_bound_systems<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    bindings: (Option<&ProtocolBindingData>, Option<&ProtocolBindingData>),
    initial_limits: (usize, Option<u64>),
    visit: impl FnOnce(RefinementSystems<'_>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    use super::protocol_system::AbstractProtocolSystem;
    use fsl_eval::simulation::model::ProtocolDefinition;
    for binding in [bindings.0, bindings.1].into_iter().flatten() {
        let mut names = std::collections::BTreeSet::new();
        if let Some(duplicate) = binding.roles.iter().find(|role| !names.insert(&role.role)) {
            return Err(ProtocolSystemsRefusal::Protocol(
                fsl_eval::simulation::protocol::ProtocolRefusal::RoleMapping {
                    role: duplicate.role.clone(),
                },
            ));
        }
    }
    let (selected, binding) = (super::read::concrete_protocol(refinement), bindings.0);
    let concrete_subject = match (selected, binding) {
        (None, None) => None,
        (Some(selected), Some(binding)) => {
            let definition = concrete
                .input
                .protocol_definition(&binding.protocol)
                .ok_or(SubjectRefusal::ProtocolSubject)?;
            let matches = match &definition {
                ProtocolDefinition::Source(protocol) => protocol.node() == Some(selected),
                ProtocolDefinition::Package(form) => {
                    concrete
                        .input
                        .package_owner()
                        .and_then(|input| input.package().node_key(form.protocol.clause()))
                        .as_ref()
                        == Some(selected)
                }
            };
            if !matches {
                return Err(SubjectRefusal::ProtocolSubject.into());
            }
            let capacities = Capacities::admit_definition(&definition, &binding.capacities)
                .map_err(ProtocolSystemsRefusal::Protocol)?;
            if !capacities.unbound().is_empty() {
                return Err(ProtocolSystemsRefusal::UnboundCapacity(
                    capacities.unbound().to_vec(),
                ));
            }
            Some(ProtocolSubject {
                model: ModelSubject {
                    simulation: concrete.clone(),
                    proof_bounds: Vec::new(),
                },
                protocol: binding.protocol.clone(),
                over: binding.over.clone(),
                roles: binding.roles.clone(),
                capacities: binding.capacities.clone(),
                memory: binding.memory.clone(),
            })
        }
        _ => return Err(SubjectRefusal::ProtocolSubject.into()),
    };
    let bind = |systems: RefinementSystems<'_>| -> Result<R, ProtocolSystemsRefusal> {
        let mut systems = fsl_replay_base::refinement::vocabulary::RefinementSystemsData {
            concrete_protocol: None,
            ..systems
        };
        if let Some(subject) = &concrete_subject {
            let (model_name, _) = subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
            let model = ModelSystem::over_model(concrete.clone(), model_name)
                .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
            systems.concrete_protocol = Some(
                if concrete.input.package_owner().is_some() {
                    AbstractProtocolSystem::new_package(model, subject)
                } else {
                    AbstractProtocolSystem::new(model, subject)
                }
                .map_err(ProtocolSystemsRefusal::Protocol)?,
            );
        }
        Ok(visit(systems))
    };
    match (super::read::abstract_side(refinement), bindings.1) {
        (AbstractSide::Model, None) => bind(open_systems_inner(
            refinement,
            concrete,
            abstract_package,
            abstract_initial,
            true,
            Some(initial_limits),
        )?),
        (AbstractSide::Protocol { clause, .. }, Some(binding)) if *clause == binding.protocol => {
            with_protocol_systems_with_initial_limit(
                refinement,
                concrete,
                abstract_package,
                abstract_initial,
                binding,
                Some(initial_limits),
                bind,
            )?
        }
        _ => Err(SubjectRefusal::ProtocolAbstractSide.into()),
    }
}

#[implements("FR-940-AC-61")]
fn open_systems_inner<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    allow_protocol: bool,
    initial_limits: Option<(usize, Option<u64>)>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if !allow_protocol && super::read::concrete_protocol(refinement).is_some() {
        return Err(SubjectRefusal::ProtocolSubject);
    }
    if !allow_protocol && !matches!(super::read::abstract_side(refinement), AbstractSide::Model) {
        return Err(SubjectRefusal::ProtocolAbstractSide);
    }
    let (concrete_model, abstract_model) =
        subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
    let universes = super::read::population_mappings(refinement)
        .map(|row| {
            concrete
                .universes
                .iter()
                .find(|universe| &universe.population == row.concrete_population())
                .map(|universe| PopulationUniverse {
                    population: row.abstract_population().clone(),
                    keys: universe.keys.clone(),
                })
                .ok_or(SubjectRefusal::NoUniverse)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let admit = |failure| SubjectRefusal::Admission(Box::new(failure));
    let mut concrete_request = concrete.clone();
    concrete_request
        .input
        .prepare_normalized_models(concrete.packages, concrete.limits.normalization)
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
        ModelSystem::over_model(concrete.clone(), concrete_model).map_err(admit)?;
    let mut abstract_system =
        ModelSystem::over_model(abstract_request.clone(), abstract_model).map_err(admit)?;
    if mapped {
        let images = mapped_initial(
            refinement,
            &concrete_system,
            &abstract_system,
            initial_limits,
        )?;
        abstract_system = abstract_system.with_initial_states(images).map_err(admit)?;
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
) -> Result<Vec<(ModelState, SelectedAnchor)>, SubjectRefusal> {
    let mut images = Vec::new();
    let mut admitted_roots =
        matches!(initial_limits, Some((_, None))).then(std::collections::BTreeSet::new);
    // One budget for every concrete initial state: the total of assignments.
    let mut budget = u128::from(abstract_system.max_candidates());
    let initial_states: Box<
        dyn Iterator<Item = Result<fsl_eval::simulation::model::ModelSimState, InitialStateRefusal>>
            + '_,
    > = match initial_limits {
        Some((limit, Some(_))) => concrete.initial_distinct_for_mapping(limit),
        Some((limit, None)) => Box::new(concrete.initial_for_check(limit)),
        None => Box::new(
            concrete
                .generated_initial()
                .map(|state| state.map_err(InitialStateRefusal::Expansion)),
        ),
    };
    for initial in initial_states {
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
                )
                .map_err(|_| SubjectRefusal::InitialEncoding)?;
            if !admitted_roots.insert(key) {
                continue;
            }
        }
        let history = initial_history(refinement, concrete, initial.state());
        let Ok(mapped) = map_state(
            refinement,
            concrete,
            abstract_system,
            initial.state(),
            &history,
        ) else {
            continue;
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
            .complete_open_fields(&mapped.visible, anchor, &slots, &mut budget)
            .map_err(SubjectRefusal::Stopped)?;
        images.extend(states.into_iter().map(|state| (state, anchor.clone())));
    }
    Ok(images)
}
