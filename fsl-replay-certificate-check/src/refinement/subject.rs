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

use super::read::vocabulary::{RefinementMemberView, RefinementRead, RefinementWorld};
use super::vocabulary::{
    AbstractInitial, ProtocolBindingData, ProtocolSystemsRefusal, RefinementSystemsData,
    SubjectRefusal,
};
use filament_exact::Stop;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{
    CapacityBinding, ModelInstance, ModelSubject, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{
    ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::{Capacities, ResolvedMemory};
use fsl_eval::simulation::{
    ExpansionStop, InitialStateRefusal, InitialStream, StateKeyError, SubjectSystem,
};
use fsl_foundation::bound::ProofBound;
use fsl_semantics::check::AbstractSide;

use fsl_semantics::model::observation::{AdmissionFailure, SelectedAnchor};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use crate::refinement::history::initial_history;
use crate::refinement::map::{map_state, subject_models};

/// Visit the actual abstract declaration owner, retaining its native input locally.
/// Dependency admission spends the concrete invocation's original ledger and
/// releases its lock before evaluation or the callback can acquire it again.
#[implements("FR-630-AC-13")]
pub(crate) fn with_refinement_abstract_world<R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    root: &dyn RefinementWorld,
    visit: impl FnOnce(&dyn RefinementWorld) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => {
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
        RefinementMemberView::Package(owner) => {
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
                    concrete.limits.normalization,
                    &mut budget,
                )
                .map_err(|refusal| {
                    ProtocolSystemsRefusal::Package(Box::new(match refusal {
                        fsl_eval::simulation::model::PendingPackageForm::World(mut failure) => {
                            *failure = match *failure {
                                fsl_package_read::bare_slot::BareSelectionFailure::NativeJoin(
                                    mut original,
                                ) => {
                                    *original = (*original).with_budget(&budget);
                                    fsl_package_read::bare_slot::BareSelectionFailure::NativeJoin(
                                        original,
                                    )
                                }
                                original => original,
                            };
                            fsl_eval::simulation::model::PendingPackageForm::World(failure)
                        }
                        fsl_eval::simulation::model::PendingPackageForm::Reward(mut failure) => {
                            *failure = match *failure {
                                fsl_package_read::bare_slot::BareSelectionFailure::NativeJoin(
                                    mut original,
                                ) => {
                                    *original = (*original).with_budget(&budget);
                                    fsl_package_read::bare_slot::BareSelectionFailure::NativeJoin(
                                        original,
                                    )
                                }
                                original => original,
                            };
                            fsl_eval::simulation::model::PendingPackageForm::Reward(failure)
                        }
                        original => original,
                    }))
                })?
            }
            .with_reference_budget(std::sync::Arc::clone(shared), identity);
            Ok(visit(&input))
        }
    }
}

/// The checker's model and protocol subjects.
pub type RefinementSystems<'a> =
    RefinementSystemsData<'a, super::protocol_system::vocabulary::AbstractProtocolSystem<'a>>;

/// A kernel stop of opening the subjects, carried as the subject's stop.
fn stopped(stop: Stop) -> SubjectRefusal {
    SubjectRefusal::Stopped(ExpansionStop::from_stop(stop))
}

/// A system admission failure as the subject's refusal; a stop stays a stop.
fn admit(failure: AdmissionFailure) -> SubjectRefusal {
    match failure {
        AdmissionFailure::Stopped(stop) => stopped(stop),
        other => SubjectRefusal::Admission(Box::new(other)),
    }
}

/// The initial states of a concrete system as a stream of refusable states.
struct Refusable<S>(S);

impl<S: InitialStream<ModelSimState, ExpansionStop>>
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

/// A copy of each of `proof_bounds`, admitted against the route.
fn copy_proof_bounds(
    proof_bounds: &[ProofBound],
    ctx: &EvalContext<'_>,
) -> Result<Vec<ProofBound>, SubjectRefusal> {
    let mut copied = Vec::new();
    super::map::reserve(&mut copied, proof_bounds.len()).map_err(SubjectRefusal::Stopped)?;
    for bound in proof_bounds {
        copied.push(
            bound
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(stopped)?,
        );
    }
    Ok(copied)
}

/// The initial states the abstract system already holds, with their anchors,
/// for the protocol system over the same model.
fn held_initial(
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<(ModelState, SelectedAnchor)>, SubjectRefusal> {
    let states = system
        .initial_states(ctx)
        .map_err(SubjectRefusal::Stopped)?;
    let mut initial = Vec::new();
    super::map::reserve(&mut initial, states.len()).map_err(SubjectRefusal::Stopped)?;
    for state in states {
        let anchor = state.required_anchor().map_err(SubjectRefusal::Stopped)?;
        initial.push((state.state().clone(), anchor.clone()));
    }
    Ok(initial)
}

/// Build both systems of `refinement`: the concrete one from `concrete`, the
/// abstract one over `abstract_package` from `abstract_initial` and the
/// derived universes.
///
/// # Errors
///
/// [`SubjectRefusal`] when a system does not admit, a universe cannot be
/// derived or the concrete subject is a protocol; the route's stop as
/// [`SubjectRefusal::Stopped`].
pub fn open_systems<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: impl Into<AbstractInitial>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if refinement.concrete_protocol().is_some() {
        return Err(SubjectRefusal::ProtocolSubject);
    }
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
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if refinement.concrete_protocol().is_some() {
        return Err(SubjectRefusal::ProtocolSubject);
    }
    open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        false,
        Some(max_states),
        ctx,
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
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, ProtocolSystemsRefusal> {
    open_protocol_systems_with_initial_limit(
        refinement,
        concrete,
        abstract_package,
        abstract_initial.into(),
        (over, capacities),
        None,
        ctx,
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
    (over, capacities): (ModelInstance, &[CapacityBinding]),
    max_states: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, ProtocolSystemsRefusal> {
    let mapped = matches!(abstract_initial, AbstractInitial::Mapped);
    let mut systems = open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        true,
        max_states,
        ctx,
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
    let mut roles = Vec::new();
    for role in protocol.roles().iter().filter(|role| !role.replicated()) {
        let model = role
            .model_selection()
            .map(str::to_owned)
            .or_else(|| {
                role.context()
                    .map(|context| context.original().package().to_owned())
            })
            .ok_or(SubjectRefusal::ProtocolAbstractSide)?;
        super::map::reserve(&mut roles, 1).map_err(SubjectRefusal::Stopped)?;
        roles.push(RoleBinding {
            role: role.name().to_owned(),
            model,
        });
    }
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
    let model = ModelSystem::over_model(
        systems.abstract_request.clone(),
        &systems.abstract_model,
        ctx,
    )
    .map_err(admit)?;
    let model = if mapped {
        let initial = held_initial(&systems.abstract_system, ctx)?;
        model.with_initial_states(initial, ctx).map_err(admit)?
    } else {
        model
    };
    let protocol_system = super::protocol_system::protocol_new(model, &subject, ctx)
        .map_err(ProtocolSystemsRefusal::Protocol)?;
    systems.abstract_protocol = Some(protocol_system);
    Ok(systems)
}

/// Keep the admitted protocol subject alive throughout replay and its output.
/// `visit` reads the systems under the caller's context.
///
/// # Errors
///
/// As [`open_protocol_systems`]; the route's stop as
/// [`SubjectRefusal::Stopped`].
#[implements("FR-630-AC-12", "FR-630-AC-13")]
pub fn with_protocol_systems_with_initial_limit<'c, R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    (abstract_initial, binding): (AbstractInitial, &ProtocolBindingData),
    max_states: Option<usize>,
    ctx: &mut EvalContext<'c>,
    visit: impl FnOnce(RefinementSystems<'_>, &mut EvalContext<'c>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    let mapped = matches!(abstract_initial, AbstractInitial::Mapped);
    let mut systems = open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        true,
        max_states,
        ctx,
    )?;
    let AbstractSide::Protocol { clause, .. } = refinement.abstract_side() else {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    };
    if *clause != binding.protocol {
        return Err(SubjectRefusal::ProtocolAbstractSide.into());
    }
    let subject = bound_subject(
        refinement,
        &systems.abstract_request,
        binding,
        Side::Abstract,
        ctx,
    )?;
    let model = ModelSystem::over_model(
        subject.model.simulation.clone(),
        &systems.abstract_model,
        ctx,
    )
    .map_err(admit)?;
    let model = if mapped {
        let initial = held_initial(&systems.abstract_system, ctx)?;
        model.with_initial_states(initial, ctx).map_err(admit)?
    } else {
        model
    };
    systems.abstract_protocol = Some(open_protocol(model, &subject, ctx)?);
    Ok(visit(systems, ctx))
}

enum Side {
    Concrete,
    Abstract,
}

#[implements("FR-149-AC-13", "FR-145-AC-1")]
fn open_protocol<'a>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    ctx: &mut EvalContext<'_>,
) -> Result<super::protocol_system::vocabulary::AbstractProtocolSystem<'a>, ProtocolSystemsRefusal>
{
    if subject.model.simulation.source_package().is_some() {
        super::protocol_system::protocol_new(model, subject, ctx)
    } else {
        super::protocol_system::protocol_new_package(model, subject, ctx)
    }
    .map_err(ProtocolSystemsRefusal::Protocol)
}

/// Resolve the declaration in the selected side's own package. The request
/// supplies bindings only, never a protocol program or a declaration key.
#[implements("FR-149-AC-13", "FR-630-AC-12", "FR-630-AC-13")]
fn bound_subject<'a>(
    refinement: &dyn RefinementRead,
    simulation: &ModelSimulationRequest<'a>,
    binding: &ProtocolBindingData,
    side: Side,
    ctx: &EvalContext<'_>,
) -> Result<ProtocolSubject<'a>, ProtocolSystemsRefusal> {
    use fsl_eval::simulation::model::ProtocolDefinition;
    use fsl_eval::simulation::protocol::{MemorySelection, ProtocolRefusal};
    let mismatch = || match side {
        Side::Concrete => SubjectRefusal::ProtocolSubject,
        Side::Abstract => SubjectRefusal::ProtocolAbstractSide,
    };
    let input = &simulation.input;
    let definition = input
        .protocol_definition(&binding.protocol)
        .ok_or_else(mismatch)?;
    let mut roles = std::collections::BTreeSet::new();
    if let Some(duplicate) = binding
        .roles
        .iter()
        .find(|entry| !roles.insert(entry.role.as_str()))
    {
        return Err(ProtocolSystemsRefusal::Protocol(
            ProtocolRefusal::RoleMapping {
                role: duplicate.role.clone(),
            },
        ));
    }
    let admitted = Capacities::admit_definition(&definition, &binding.capacities)
        .map_err(ProtocolSystemsRefusal::Protocol)?;
    if !admitted.unbound().is_empty() {
        return Err(ProtocolSystemsRefusal::UnboundCapacity(
            admitted.unbound().to_vec(),
        ));
    }
    let parallels = binding.memory.parallels();
    let mut selections = Vec::new();
    super::map::reserve(&mut selections, parallels.len()).map_err(SubjectRefusal::Stopped)?;
    for entry in parallels {
        selections.push(MemorySelection {
            parallel: entry.parallel.clone(),
            model: entry.model,
        });
    }
    let memory = ResolvedMemory::resolve_definition(&definition, &selections)
        .map_err(|cause| ProtocolSystemsRefusal::Protocol(ProtocolRefusal::Memory(cause)))?;
    if memory != binding.memory {
        return Err(mismatch().into());
    }
    match definition {
        ProtocolDefinition::Source(protocol) => {
            if matches!(side, Side::Concrete) && protocol.node() != refinement.concrete_protocol() {
                return Err(mismatch().into());
            }
        }
        ProtocolDefinition::Package(form) => {
            let selected = form.protocol.clause();
            match side {
                Side::Concrete => {
                    let key = match input.package_owner() {
                        Some(owner) => owner
                            .package()
                            .node_key(selected, ctx.bounds(), ctx.builder())
                            .map_err(stopped)?,
                        None => None,
                    }
                    .ok_or_else(mismatch)?;
                    let RefinementMemberView::Package(package) = refinement.member_view() else {
                        return Err(mismatch().into());
                    };
                    // A shared spelling is insufficient. Each declared member must
                    // occur in this protocol's admitted execution topology.
                    let owns = |id: &filament_contract_model::CheckedNodeId| {
                        id == selected
                            || id == form.protocol.finish()
                            || form.protocol.controls().contains(&id)
                            || form.protocol.channels().contains(&id)
                            || form.protocol.roles().contains(&id)
                            || form.protocol.compensations().contains(&id)
                    };
                    if Some(&key) != refinement.concrete_protocol()
                        || package
                            .steps
                            .iter()
                            .filter(|row| row.class.is_none())
                            .filter_map(|row| row.source_node)
                            .any(|id| !owns(id))
                    {
                        return Err(mismatch().into());
                    }
                }
                Side::Abstract => {
                    let RefinementMemberView::Package(owner) = refinement.member_view() else {
                        return Err(mismatch().into());
                    };
                    let node = match owner.protocol {
                        Some(filament_contract_model::RefinementKey::Local(node)) => node,
                        Some(filament_contract_model::RefinementKey::External(key))
                            if input.admitted_package().map(|package| package.name())
                                == Some(key.package.as_ref()) =>
                        {
                            &key.node
                        }
                        _ => return Err(mismatch().into()),
                    };
                    if selected != node || !form.protocol.requirements().is_empty() {
                        return Err(mismatch().into());
                    }
                }
            }
        }
    }
    // ProtocolSystem admission checks the role and over-object bindings
    // against the selected definition, with typed RoleMapping/OverBinding errors.
    Ok(ProtocolSubject {
        model: ModelSubject {
            simulation: simulation.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: binding.protocol.clone(),
        over: binding.over.clone(),
        roles: binding.roles.clone(),
        capacities: binding.capacities.clone(),
        memory,
    })
}

/// Hold both request-owned protocol subjects for the duration of replay.
/// `visit` reads the systems under the caller's context.
#[implements("FR-149-AC-13", "FR-145-AC-1")]
pub(crate) fn with_bound_systems<'c, R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    world: &dyn RefinementWorld,
    request: &crate::certificate::simulation::SimulationCertificateRequest<'_>,
    max_states: Option<usize>,
    ctx: &mut EvalContext<'c>,
    visit: impl FnOnce(RefinementSystems<'_>, &mut EvalContext<'c>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
    let with_concrete = |systems: RefinementSystems<'_>, ctx: &mut EvalContext<'c>| match (
        refinement.concrete_protocol(),
        request.concrete_protocol_binding.as_ref(),
    ) {
        (None, None) => Ok(visit(systems, ctx)),
        (Some(_), Some(binding)) => {
            let mut simulation = concrete.clone();
            simulation.input = systems.concrete.input().clone();
            let mut subject = bound_subject(refinement, &simulation, binding, Side::Concrete, ctx)?;
            subject.model.proof_bounds = copy_proof_bounds(&request.concrete.proof_bounds, ctx)?;
            let model = ModelSystem::over_model(
                subject.model.simulation.clone(),
                subject_models(refinement)
                    .ok_or(SubjectRefusal::NoModels)?
                    .0,
                ctx,
            )
            .map_err(admit)?
            .with_proof_bounds(&subject.model.proof_bounds, ctx.bounds(), ctx.builder())
            .map_err(stopped)?;
            let concrete_protocol = open_protocol(model, &subject, ctx)?;
            Ok(visit(
                RefinementSystemsData {
                    concrete_protocol: Some(concrete_protocol),
                    ..systems
                },
                ctx,
            ))
        }
        _ => Err(SubjectRefusal::ProtocolSubject.into()),
    };
    match (
        refinement.abstract_side(),
        request.abstract_protocol_binding.as_ref(),
    ) {
        (AbstractSide::Model, None) => {
            let systems = open_systems_inner(
                refinement,
                concrete,
                world,
                request.abstract_initial.clone(),
                false,
                max_states,
                ctx,
            )?;
            with_concrete(systems, ctx)
        }
        (AbstractSide::Protocol { .. }, Some(binding)) => with_protocol_systems_with_initial_limit(
            refinement,
            concrete,
            world,
            (request.abstract_initial.clone(), binding),
            max_states,
            ctx,
            with_concrete,
        )?,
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
    max_states: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    if !allow_protocol && !matches!(refinement.abstract_side(), AbstractSide::Model) {
        return Err(SubjectRefusal::ProtocolAbstractSide);
    }
    let (concrete_model, abstract_model) =
        subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
    let mut universes = Vec::new();
    for row in refinement.populations() {
        let universe = concrete
            .universes
            .iter()
            .find(|universe| &universe.population == row.concrete_population())
            .ok_or(SubjectRefusal::NoUniverse)?;
        super::map::reserve(&mut universes, 1).map_err(SubjectRefusal::Stopped)?;
        universes.push(PopulationUniverse {
            population: row.abstract_population().clone(),
            keys: universe.keys.clone(),
        });
    }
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
    let mut abstract_input = super::read::refinement_input(abstract_package);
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
            max_states,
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
/// The route's stop is [`SubjectRefusal::Stopped`], never a skipped state.
fn mapped_initial(
    refinement: &dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    max_states: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<(ModelState, SelectedAnchor)>, SubjectRefusal> {
    let mut images = Vec::new();
    let mut admitted_roots = std::collections::BTreeSet::new();
    // One budget for every concrete initial state: the total of assignments.
    let mut budget = u128::from(abstract_system.max_candidates());
    let mut initial_states: Box<dyn InitialStream<ModelSimState, InitialStateRefusal> + '_> =
        match max_states {
            Some(limit) => Box::new(concrete.initial_for_check(limit)),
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
        if max_states.is_some() {
            let (key, _) = concrete
                .state_key(
                    &initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                )
                .map_err(|error| match error {
                    StateKeyError::Encoding(_) => SubjectRefusal::InitialEncoding,
                    StateKeyError::Stopped(stop) => stopped(stop),
                })?;
            if !admitted_roots.insert(key) {
                continue;
            }
        }
        let history =
            initial_history(refinement, concrete, initial.state(), ctx).map_err(stopped)?;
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
        let mut slots = Vec::new();
        super::map::reserve(&mut slots, mapped.hidden.len()).map_err(SubjectRefusal::Stopped)?;
        for slot in &mapped.hidden {
            slots.push((
                slot.object.population.clone(),
                slot.object.key.clone(),
                slot.field.clone(),
            ));
        }
        let anchor = initial.required_anchor().map_err(SubjectRefusal::Stopped)?;
        let states = abstract_system
            .complete_open_fields(&mapped.visible, anchor, &slots, &mut budget, ctx)
            .map_err(SubjectRefusal::Stopped)?;
        super::map::reserve(&mut images, states.len()).map_err(SubjectRefusal::Stopped)?;
        for state in states {
            images.push((state, anchor.clone()));
        }
    }
    Ok(images)
}
