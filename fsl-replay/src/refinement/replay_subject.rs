// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native subject bindings and checked-package admission for refinement replay.

use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::budget::Budget;
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;

use crate::certificate::simulation::{find_declared, Declared, SimulationCertificateRequest};
use crate::model_check::limits::{ModelCheckLimit, ModelCheckLimits, ReachedLimit};
use crate::ReplayRefusal;

use super::{
    open_protocol_systems_with_initial_limit, open_systems_with_initial_limit,
    AbstractProtocolBinding, ProtocolSystemsRefusal, RefinementRead, RefinementSystems,
    RefinementWorld, SubjectRefusal,
};

/// The native claim and bindings from which refinement replay opens both
/// subjects. The simulation request is the same plain claim-and-subject
/// record used by its certificate checker.
pub struct RefinementReplayRequest<'p, 'r> {
    /// The checked concrete package, refinement name and initial bindings.
    pub subject: SimulationCertificateRequest<'p>,
    /// The native over-object and capacity bindings for a protocol abstract
    /// side. The checker reads the protocol itself from its checked owner.
    pub abstract_protocol_binding: Option<AbstractProtocolBinding>,
    /// The original replay's expansion and model-check ceilings.
    pub limits: ModelCheckLimits,
    /// The original item's retained-byte allowance. A borrowed allowance
    /// shares its existing counters with the checker; no replacement ledger
    /// is constructed when one is supplied.
    pub retained: Option<&'r Budget>,
}

/// Open fresh checker systems and keep the borrowed refinement local to its
/// checked owner. Source and package replay use this same admission path.
#[implements(
    "FR-145-AC-1",
    "FR-145-AC-6",
    "FR-145-AC-7",
    "FR-255-AC-28",
    "FR-255-AC-30",
    "FR-255-AC-47"
)]
pub(crate) fn with_systems_accounted<R>(
    request: &RefinementReplayRequest<'_, '_>,
    stopped: impl FnOnce(ReachedLimit) -> R,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<(R, Option<(u64, u64)>), ReplayRefusal> {
    let declared = find_declared(
        &request.subject.concrete.package,
        &request.subject.refinement,
    )
    .ok_or_else(|| ReplayRefusal::UnknownRefinement {
        refinement: request.subject.refinement.clone(),
    })?;
    let refinement: &dyn RefinementRead = match &declared {
        Declared::Source(_, refinement) => *refinement,
        Declared::Package(_, refinement) => refinement,
    };
    let abstract_world: &dyn RefinementWorld = match &declared {
        Declared::Source(package, _) => match refinement.abstract_side() {
            AbstractSide::Protocol {
                dependency: Some(identity),
                ..
            } => package
                .dependencies()
                .get(identity)
                .map(std::sync::Arc::as_ref)
                .ok_or_else(|| {
                    ReplayRefusal::RefinementSubject(Box::new(ProtocolSystemsRefusal::Subject(
                        SubjectRefusal::ProtocolAbstractSide,
                    )))
                })?,
            _ => *package,
        },
        Declared::Package(owner, _) => *owner,
    };
    let concrete = request.subject.concrete.simulation();
    let opened = match refinement.abstract_side() {
        AbstractSide::Model => open_systems_with_initial_limit(
            refinement,
            &concrete,
            abstract_world,
            request.subject.abstract_initial.clone(),
            request.limits.limits.max_states,
        )
        .map_err(ProtocolSystemsRefusal::Subject),
        AbstractSide::Protocol { .. } => {
            let binding = request.abstract_protocol_binding.as_ref().ok_or_else(|| {
                ReplayRefusal::RefinementSubject(Box::new(ProtocolSystemsRefusal::Subject(
                    SubjectRefusal::ProtocolAbstractSide,
                )))
            })?;
            open_protocol_systems_with_initial_limit(
                refinement,
                &concrete,
                abstract_world,
                request.subject.abstract_initial.clone(),
                binding.over.clone(),
                &binding.capacities,
                Some(request.limits.limits.max_states),
            )
        }
    };
    let mut systems = match opened {
        Ok(systems) => systems,
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialStateLimit(limit))) => {
            return Ok((
                stopped(ReachedLimit {
                    limit: ModelCheckLimit::MaxStates,
                    value: crate::timed::explore::widen(limit),
                }),
                None,
            ));
        }
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop)))
            if !stop.is_internal_failure() && stop.limit.is_some() =>
        {
            let reached = match stop.limit {
                Some(ExpansionLimit::EvaluationMeter(counter)) => ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter { counter },
                    value: crate::model_check::limits::meter_bound(&concrete.meter, counter),
                },
                Some(ExpansionLimit::MaxCandidates) => ReachedLimit {
                    limit: ModelCheckLimit::MaxCandidates,
                    value: concrete.expansion.max_candidates,
                },
                None => {
                    return Err(ReplayRefusal::RefinementSubject(Box::new(
                        ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop)),
                    )))
                }
            };
            return Ok((stopped(reached), None));
        }
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Admission(failure))) => {
            return Err(ReplayRefusal::Admission(*failure));
        }
        Err(refusal) => return Err(ReplayRefusal::RefinementSubject(Box::new(refusal))),
    };
    systems.concrete = systems
        .concrete
        .with_proof_bounds(&request.subject.concrete.proof_bounds);
    systems.abstract_system = systems
        .abstract_system
        .with_proof_bounds(&request.subject.concrete.proof_bounds);
    if let Some(protocol) = systems.abstract_protocol.as_ref() {
        protocol.bound_replay_transitions(crate::timed::explore::widen(
            request.limits.limits.max_transitions,
        ));
        if let Some(retained) = request.retained {
            protocol.share_replay_retained(retained);
        }
    }
    let result = read(refinement, &systems);
    let transitions = systems
        .abstract_protocol
        .as_ref()
        .map(|protocol| protocol.replay_transitions());
    result.map(|result| (result, transitions))
}

#[implements("FR-145-AC-1", "FR-145-AC-7")]
pub(crate) fn with_systems<R>(
    request: &RefinementReplayRequest<'_, '_>,
    stopped: impl FnOnce(ReachedLimit) -> R,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<R, ReplayRefusal> {
    with_systems_accounted(request, stopped, read).map(|(result, _)| result)
}
