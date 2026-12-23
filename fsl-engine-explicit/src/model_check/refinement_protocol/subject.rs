// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opens the protocol bindings needed by explicit refinement.

use fsl_engine_kernel::model_check::refinement_kernel::{
    map::subject_models,
    read::{abstract_side, concrete_protocol},
    subject::{open_systems_inner, RefinementSystems},
};
use fsl_engine_kernel::model_check::refinement_protocol_system::AbstractProtocolSystem;
use fsl_eval::context::EvalContext;
#[cfg(test)]
use fsl_eval::model_subject::{CapacityBinding, ModelInstance, RoleBinding};
use fsl_eval::model_subject::{ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::protocol::Capacities;
#[cfg(test)]
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_eval::simulation::ExpansionFailure;
use fsl_replay_base::refinement::read::vocabulary::{RefinementRead, RefinementWorld};
use fsl_replay_base::refinement::vocabulary::{
    AbstractInitial, ProtocolBindingData, ProtocolSystemsRefusal, SubjectRefusal,
};
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;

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

/// Open a refinement for explicit-state checking and bound the mapped
/// initial-state construction by the concrete state budget.
///
/// # Errors
///
/// As [`fsl_engine_kernel::model_check::refinement_kernel::subject::open_systems`], plus an initial state limit or encoding refusal.
pub fn open_systems_with_initial_limit<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementSystems<'a>, SubjectRefusal> {
    open_systems_inner(
        refinement,
        concrete,
        abstract_package,
        abstract_initial,
        false,
        Some((max_states, None)),
        ctx,
    )
}

/// The initial states the abstract system already holds, with their anchors,
/// for the protocol system over the same model.
fn held_initial(
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<
    Vec<(
        fsl_semantics::model::state::ModelState,
        fsl_semantics::model::observation::SelectedAnchor,
    )>,
    SubjectRefusal,
> {
    system
        .initial_states(ctx)
        .map_err(SubjectRefusal::Stopped)?
        .iter()
        .map(|state| Ok((state.state().clone(), state.required_anchor()?.clone())))
        .collect::<Result<Vec<_>, ExpansionFailure>>()
        .map_err(SubjectRefusal::Stopped)
}

/// Build model mapping systems and the abstract protocol system selected by
/// the admitted refinement. The request supplies its `over` binding and the
/// capacity binding of the clause's symbolic capacities (FSpec FR-785); the
/// clause, roles and resolved default memory come from the checked package.
///
/// # Errors
///
/// [`ProtocolSystemsRefusal::Subject`] as [`fsl_engine_kernel::model_check::refinement_kernel::subject::open_systems`];
/// [`ProtocolSystemsRefusal::Capacity`] for a refused capacity binding, and
/// [`ProtocolSystemsRefusal::UnboundCapacity`] for a capacity name it leaves
/// unbound, before the protocol system is built.
#[cfg(test)]
pub(crate) fn open_protocol_systems<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: impl Into<AbstractInitial>,
    over: ModelInstance,
    capacities: &[CapacityBinding],
) -> Result<RefinementSystems<'a>, ProtocolSystemsRefusal> {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        open_protocol_systems_with_initial_limit(
            refinement,
            concrete,
            abstract_package,
            abstract_initial.into(),
            over,
            capacities,
            None,
            ctx,
        )
    })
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
#[cfg(test)]
pub(super) fn open_protocol_systems_with_initial_limit<'a>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'a>,
    abstract_package: &'a dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    over: ModelInstance,
    capacities: &[CapacityBinding],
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
        max_states.map(|count| (count, None)),
        ctx,
    )?;
    let AbstractSide::Protocol { clause, .. } = abstract_side(refinement) else {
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
    let model = ModelSystem::over_model(
        systems.abstract_request.clone(),
        &systems.abstract_model,
        ctx,
    )
    .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
    let model = if mapped {
        let initial = systems
            .abstract_system
            .initial_states(ctx)
            .map_err(SubjectRefusal::Stopped)?
            .iter()
            .map(|state| Ok((state.state().clone(), state.required_anchor()?.clone())))
            .collect::<Result<Vec<_>, ExpansionFailure>>()
            .map_err(SubjectRefusal::Stopped)?;
        model
            .with_initial_states(initial, ctx)
            .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?
    } else {
        model
    };
    let protocol_system = AbstractProtocolSystem::new(model, &subject, ctx)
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
fn with_protocol_systems_with_initial_limit<'c, R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    binding: &ProtocolBindingData,
    initial_limits: Option<(usize, Option<u64>)>,
    ctx: &mut EvalContext<'c>,
    visit: impl FnOnce(RefinementSystems<'_>, &mut EvalContext<'c>) -> R,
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
        ctx,
    )?;
    let AbstractSide::Protocol { clause, .. } = abstract_side(refinement) else {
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
    let model = ModelSystem::over_model(
        subject.model.simulation.clone(),
        &systems.abstract_model,
        ctx,
    )
    .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
    let model = if mapped {
        let initial = held_initial(&systems.abstract_system, ctx)?;
        model
            .with_initial_states(initial, ctx)
            .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?
    } else {
        model
    };
    systems.abstract_protocol = Some(
        if abstract_package.source_package().is_some() {
            AbstractProtocolSystem::new(model, &subject, ctx)
        } else {
            AbstractProtocolSystem::new_package(model, &subject, ctx)
        }
        .map_err(ProtocolSystemsRefusal::Protocol)?,
    );
    Ok(visit(systems, ctx))
}

/// Bind each selected protocol to its own checked declaration and keep any
/// borrowed package program alive until exploration or output finishes.
/// The initial limits pair the state count with the producer's optional
/// resident ceiling. Independent reopening supplies no producer ceiling.
#[implements("FR-136-AC-15", "FR-940-AC-81")]
#[implements("FR-126-AC-34")]
pub fn with_bound_systems<'c, R>(
    refinement: &dyn RefinementRead,
    concrete: &ModelSimulationRequest<'_>,
    abstract_package: &dyn RefinementWorld,
    abstract_initial: AbstractInitial,
    bindings: (Option<&ProtocolBindingData>, Option<&ProtocolBindingData>),
    initial_limits: (usize, Option<u64>),
    ctx: &mut EvalContext<'c>,
    visit: impl FnOnce(RefinementSystems<'_>, &mut EvalContext<'c>) -> R,
) -> Result<R, ProtocolSystemsRefusal> {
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
    let (selected, binding) = (concrete_protocol(refinement), bindings.0);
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
                    let key = match concrete.input.package_owner() {
                        Some(input) => input
                            .package()
                            .node_key(form.protocol.clause(), ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                SubjectRefusal::Stopped(ExpansionFailure::from_stop(stop))
                            })?,
                        None => None,
                    };
                    key.as_ref() == Some(selected)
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
    let bind = |systems: RefinementSystems<'_>,
                ctx: &mut EvalContext<'c>|
     -> Result<R, ProtocolSystemsRefusal> {
        let mut systems = fsl_replay_base::refinement::vocabulary::RefinementSystemsData {
            concrete_protocol: None,
            ..systems
        };
        if let Some(subject) = &concrete_subject {
            let (model_name, _) = subject_models(refinement).ok_or(SubjectRefusal::NoModels)?;
            let model = ModelSystem::over_model(concrete.clone(), model_name, ctx)
                .map_err(|failure| SubjectRefusal::Admission(Box::new(failure)))?;
            systems.concrete_protocol = Some(
                if concrete.input.package_owner().is_some() {
                    AbstractProtocolSystem::new_package(model, subject, ctx)
                } else {
                    AbstractProtocolSystem::new(model, subject, ctx)
                }
                .map_err(ProtocolSystemsRefusal::Protocol)?,
            );
        }
        Ok(visit(systems, ctx))
    };
    match (abstract_side(refinement), bindings.1) {
        (AbstractSide::Model, None) => {
            let systems = open_systems_inner(
                refinement,
                concrete,
                abstract_package,
                abstract_initial,
                true,
                Some(initial_limits),
                ctx,
            )?;
            bind(systems, ctx)
        }
        (AbstractSide::Protocol { clause, .. }, Some(binding)) if *clause == binding.protocol => {
            with_protocol_systems_with_initial_limit(
                refinement,
                concrete,
                abstract_package,
                abstract_initial,
                binding,
                Some(initial_limits),
                ctx,
                bind,
            )?
        }
        _ => Err(SubjectRefusal::ProtocolAbstractSide.into()),
    }
}
