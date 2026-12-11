// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 "Subjects and pre-check" and FR-145 "Systems": the two
//! `ModelSystem`s of a refinement's subjects, built the one way the engine
//! and replay both build them.
//!
//! The concrete system is over the refinement's concrete model, with the
//! concrete subject's request. The abstract system is over its abstract model
//! with the abstract subject's initial snapshots and the derived universes:
//! each abstract population's universe is the concrete universe of its
//! source population (ADR-020 RM-2).

use super::read::{RefinementRead, RefinementWorld};
use fsl_eval::model_subject::{
    CapacityBinding, ModelInstance, ModelSubject, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem, PopulationUniverse};
use fsl_eval::simulation::protocol::{
    Capacities, CapacityRefusal, ResolvedMemory, UnboundCapacity,
};
use fsl_eval::simulation::{ExpansionStop, InitialStateRefusal, SubjectSystem};
use fsl_semantics::check::AbstractSide;

use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef, SelectedAnchor};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use crate::refinement::history::initial_history;
use crate::refinement::map::{map_state, subject_models};

/// Request-owned binding for the selected abstract protocol subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbstractProtocolBinding {
    /// The object bound to the protocol's checked `over` input.
    pub over: ModelInstance,
    /// The binding of the clause's symbolic capacities (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
}

/// The abstract subject's initial states (FSL FR-630 "Request item").
#[derive(Clone, Debug)]
pub enum AbstractInitial {
    /// The abstract subject names these FR-106 initial snapshots.
    Snapshots(Vec<DocumentRef>),
    /// The abstract subject is absent: its initial states are the abstract
    /// states the mapping gives the concrete initial states (FR-144).
    Mapped,
}

impl From<Vec<DocumentRef>> for AbstractInitial {
    fn from(snapshots: Vec<DocumentRef>) -> Self {
        Self::Snapshots(snapshots)
    }
}

impl From<Option<Vec<DocumentRef>>> for AbstractInitial {
    fn from(snapshots: Option<Vec<DocumentRef>>) -> Self {
        snapshots.map_or(Self::Mapped, Self::Snapshots)
    }
}

/// Why a refinement's subjects have no systems.
#[derive(Debug)]
pub enum SubjectRefusal {
    /// A subject's model system did not admit (FR-106's record).
    Admission(Box<AdmissionFailure>),
    /// The refinement maps no population or object, so it names no model.
    NoModels,
    /// An abstract population's source population has no universe in the
    /// concrete request.
    NoUniverse,
    /// The refinement's step rows select a concrete protocol (FR-136). The
    /// systems here explore a concrete model, and a protocol subject's
    /// refinement check (FR-142, FR-145) is not built yet.
    ProtocolSubject,
    /// The abstract subject is a protocol clause, whose steps FR-148 decides
    /// and no model system does.
    ProtocolAbstractSide,
    /// Building the abstract initial states from the mapping stopped on a
    /// budget (FSL FR-630 "Request item"): the run is incomplete, naming it.
    Stopped(ExpansionStop),
    /// Mapping another distinct concrete initial state would exceed the
    /// explicit-state check's budget.
    InitialStateLimit(usize),
    /// A concrete initial state had no canonical encoding.
    InitialEncoding,
    /// The concrete initial iterator returned its typed construction fault.
    InitialConstruction(fsl_eval::simulation::protocol::ProtocolRefusal),
}

/// Why [`open_protocol_systems`] built no systems: a subject refusal, or a
/// refusal of the request's capacity binding of the abstract protocol
/// (FSpec FR-785 "Admission").
#[derive(Debug)]
pub enum ProtocolSystemsRefusal {
    /// The subjects do not open, as for [`open_systems`].
    Subject(SubjectRefusal),
    /// The capacity binding is refused.
    Capacity(CapacityRefusal),
    /// The native protocol opener's original typed refusal.
    Protocol(fsl_eval::simulation::protocol::ProtocolRefusal),
    /// The authenticated dependency's original package-input construction refusal.
    Package(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// The original cumulative native ledger is absent or poisoned.
    BudgetUnavailable,
    /// The capacity binding leaves these capacity names unbound:
    /// requires-bound.
    UnboundCapacity(Vec<UnboundCapacity>),
}

impl From<SubjectRefusal> for ProtocolSystemsRefusal {
    fn from(refusal: SubjectRefusal) -> Self {
        Self::Subject(refusal)
    }
}

/// Visit the actual abstract declaration owner, retaining its native input locally.
/// Dependency admission spends the concrete invocation's original ledger and
/// releases its lock before evaluation or the callback can acquire it again.
#[implements("FR-630-AC-13")]
pub(crate) fn with_refinement_abstract_world<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    root: &dyn RefinementWorld,
    cancel: &filament_exact::Cancel,
    visit: impl FnOnce(&dyn RefinementWorld) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    match refinement.member_view() {
        super::read::RefinementMemberView::Source(owner) => {
            let AbstractSide::Protocol {
                dependency: Some(identity),
                ..
            } = owner.abstract_side()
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
        super::read::RefinementMemberView::Package(owner) => {
            let Some(filament_contract_model::RefinementKey::External(key)) = owner.protocol else {
                return Ok(visit(root));
            };
            let root = root
                .package_model_input()
                .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
            if root.package().package().name() == key.package.as_ref()
                && root.package().package().term(&key.node).is_some()
            {
                return Ok(visit(root));
            }
            let dependency = root
                .package()
                .dependency_views()
                .iter()
                .find(|candidate| {
                    candidate.package().name() == key.package.as_ref()
                        && candidate.package().term(&key.node).is_some()
                })
                .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
            let (shared, identity) = concrete
                .input
                .reference_budget()
                .ok_or(ProtocolSystemsRefusal::BudgetUnavailable)?;
            let input = {
                let mut budget = shared
                    .lock()
                    .map_err(|_| ProtocolSystemsRefusal::BudgetUnavailable)?;
                fsl_eval::simulation::model::PackageModelInput::of_cancellable(
                    dependency,
                    concrete.packages,
                    concrete.normalization,
                    cancel,
                    Some(&mut budget),
                )
                .map_err(|refusal| {
                    ProtocolSystemsRefusal::Package(Box::new(match refusal {
                        fsl_eval::simulation::model::PendingPackageForm::World(
                            fsl_package::BareSelectionFailure::NativeJoin(failure),
                        ) => fsl_eval::simulation::model::PendingPackageForm::World(
                            fsl_package::BareSelectionFailure::NativeJoin(
                                failure.with_budget(&budget),
                            ),
                        ),
                        fsl_eval::simulation::model::PendingPackageForm::Reward(
                            fsl_package::BareSelectionFailure::NativeJoin(failure),
                        ) => fsl_eval::simulation::model::PendingPackageForm::Reward(
                            fsl_package::BareSelectionFailure::NativeJoin(
                                failure.with_budget(&budget),
                            ),
                        ),
                        original => original,
                    }))
                })?
            }
            .with_reference_budget(std::sync::Arc::clone(shared), identity);
            Ok(visit(&input))
        }
    }
}

/// The concrete and abstract systems of `refinement`.
pub struct RefinementSystemsData<'a, P> {
    /// The system whose states a refinement explores and maps.
    pub concrete: ModelSystem<'a>,
    /// The system the mapped states are built in and judged by.
    pub abstract_system: ModelSystem<'a>,
    /// The abstract model request from which protocol systems are built.
    pub abstract_request: ModelSimulationRequest<'a>,
    /// The selected abstract model's package identity.
    pub abstract_model: String,
    /// The admitted abstract protocol system when the abstract side is a
    /// protocol subject. Replay uses the same system that produced the run.
    pub abstract_protocol: Option<P>,
}

/// The checker's model and protocol subjects.
pub type RefinementSystems<'a> =
    RefinementSystemsData<'a, super::protocol_system::AbstractProtocolSystem<'a>>;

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
        Some(max_states),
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
pub fn open_protocol_systems_with_initial_limit<'a>(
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
        max_states,
    )?;
    let AbstractSide::Protocol { clause, .. } = refinement.abstract_side() else {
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
                .map(str::to_owned)
                .or_else(|| {
                    role.context()
                        .map(|context| context.original().package().to_owned())
                })
                .map(|model| RoleBinding {
                    role: role.name().to_owned(),
                    model,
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

/// Keep the admitted protocol subject alive throughout replay and its output.
#[implements("FR-630-AC-12", "FR-630-AC-13")]
pub fn with_protocol_systems_with_initial_limit<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    binding: &AbstractProtocolBinding,
    max_states: Option<usize>,
    visit: impl FnOnce(RefinementSystems<'_>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    if abstract_package.source_package().is_some() {
        return open_protocol_systems_with_initial_limit(
            refinement,
            concrete,
            abstract_package,
            abstract_initial,
            binding.over.clone(),
            &binding.capacities,
            max_states,
        )
        .map(visit);
    }
    let mapped = matches!(abstract_initial, AbstractInitial::Mapped);
    let mut systems = open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        true,
        max_states,
    )?;
    let AbstractSide::Protocol { clause, .. } = refinement.abstract_side() else {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    };
    let input = &systems.abstract_request.input;
    let definition = input
        .protocol_definition(clause)
        .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
    let admitted = Capacities::admit_definition(&definition, &binding.capacities)
        .map_err(ProtocolSystemsRefusal::Protocol)?;
    if !admitted.unbound().is_empty() {
        return Err(ProtocolSystemsRefusal::UnboundCapacity(
            admitted.unbound().to_vec(),
        ));
    }
    let memory = ResolvedMemory::resolve_definition(&definition, &[]).map_err(|cause| {
        ProtocolSystemsRefusal::Protocol(fsl_eval::simulation::protocol::ProtocolRefusal::Memory(
            cause,
        ))
    })?;
    let fsl_eval::simulation::model::ProtocolDefinition::Package(form) = definition else {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    };
    if !form.protocol.requirements().is_empty() {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    }
    if let super::read::RefinementMemberView::Package(owner) = refinement.member_view() {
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
    let program = fsl_eval::simulation::protocol::PackageProtocolProgram::with_memory(
        input,
        *form,
        memory.clone(),
    )
    .map_err(|cause| ProtocolSystemsRefusal::Protocol(cause.into_protocol()))?;
    let roles = program
        .roles
        .iter()
        .filter(|role| !role.replicated && !role.whole_model)
        .map(|role| RoleBinding {
            role: role.name.clone(),
            model: role.model_package.clone(),
        })
        .collect();
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: systems.abstract_request.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: clause.clone(),
        over: binding.over.clone(),
        roles,
        capacities: binding.capacities.clone(),
        memory,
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
        super::protocol_system::AbstractProtocolSystem::new_package(model, &subject)
            .map_err(ProtocolSystemsRefusal::Protocol)?,
    );
    Ok(visit(systems))
}

#[implements("FR-940-AC-61")]
fn open_systems_inner<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    allow_protocol: bool,
    max_states: Option<usize>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if refinement.concrete_protocol().is_some() {
        return Err(SubjectRefusal::ProtocolSubject);
    }
    if !allow_protocol && !matches!(refinement.abstract_side(), AbstractSide::Model) {
        return Err(SubjectRefusal::ProtocolAbstractSide);
    }
    let (concrete_model, abstract_model) =
        subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
    let universes = refinement
        .populations()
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
        .prepare_normalized_models(concrete.packages, concrete.normalization)
        .map_err(admit)?;
    let concrete = &concrete_request;
    let (snapshots, mapped) = match abstract_initial {
        AbstractInitial::Snapshots(snapshots) => (snapshots, false),
        AbstractInitial::Mapped => (Vec::new(), true),
    };
    let mut abstract_input = abstract_package.refinement_input();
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
        normalization: concrete.normalization,
        snapshots: concrete.snapshots,
        initial: snapshots,
        universes,
        observation: concrete.observation,
        expansion: concrete.expansion,
        meter: concrete.meter,
        emit: concrete.emit,
    };
    let concrete_system =
        ModelSystem::over_model(concrete.clone(), concrete_model).map_err(admit)?;
    let mut abstract_system =
        ModelSystem::over_model(abstract_request.clone(), abstract_model).map_err(admit)?;
    if mapped {
        let images = mapped_initial(refinement, &concrete_system, &abstract_system, max_states)?;
        abstract_system = abstract_system.with_initial_states(images).map_err(admit)?;
    }
    Ok(RefinementSystems {
        concrete: concrete_system,
        abstract_system,
        abstract_request,
        abstract_model: abstract_model.to_owned(),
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
fn mapped_initial(
    refinement: &dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    max_states: Option<usize>,
) -> Result<Vec<(ModelState, SelectedAnchor)>, SubjectRefusal> {
    let mut images = Vec::new();
    let mut admitted_roots = std::collections::BTreeSet::new();
    // One budget for every concrete initial state: the total of assignments.
    let mut budget = u128::from(abstract_system.max_candidates());
    let initial_states: Box<
        dyn Iterator<Item = Result<fsl_eval::simulation::model::ModelSimState, InitialStateRefusal>>
            + '_,
    > = match max_states {
        Some(limit) => Box::new(concrete.initial_for_check(limit)),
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
        if max_states.is_some() {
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
