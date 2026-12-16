// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native subject bindings and checked-package admission for refinement replay.

use crate::refinement::protocol_system::{
    protocol_bound_replay_transitions, protocol_replay_transitions, protocol_share_replay_retained,
};
use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::budget::Budget;
use ix_trace_rs::implements;

use crate::certificate::simulation::{
    find_declared, preparation_cancellation, Declared, SimulationCertificateRequest,
};
use crate::execute::refusal::ReplayRefusal;
use crate::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

use crate::refinement::{ProtocolSystemsRefusal, RefinementSystems, SubjectRefusal};
use fsl_replay_base::refinement::read::vocabulary::{RefinementRead, RefinementWorld};

/// The native claim and bindings from which refinement replay opens both
/// subjects. The simulation request is the same plain claim-and-subject
/// record used by its certificate checker.
pub struct RefinementReplayRequest<'p, 'r> {
    /// The original caller cancellation handle for admission and replay.
    pub cancel: &'r filament_exact::Cancel,
    /// The checked concrete package, refinement name and initial bindings.
    pub subject: SimulationCertificateRequest<'p>,
    /// The original replay's expansion and model-check ceilings.
    pub limits: ModelCheckLimits,
    /// The original item's retained-byte allowance. A borrowed allowance
    /// shares its existing counters with the checker; no replacement ledger
    /// is constructed when one is supplied.
    pub retained: Option<&'r Budget>,
}

/// Whether a completed native result already records a resource stop.
pub(crate) trait ReplayCompletion {
    fn has_resource_stop(&self) -> bool;
}

impl ReplayCompletion for crate::RefinementTraceSettlement {
    #[implements("FR-145-AC-9")]
    fn has_resource_stop(&self) -> bool {
        match self {
            Self::Stopped(_) => true,
            Self::Reproduced { .. } | Self::Inconclusive(_) => false,
        }
    }
}

impl ReplayCompletion for crate::ProtocolAssumptionReplaySettlement {
    #[implements("FR-145-AC-9")]
    fn has_resource_stop(&self) -> bool {
        match self {
            Self::Stopped(_) => true,
            Self::Reproduced | Self::Inconclusive(_) => false,
        }
    }
}

#[cfg(test)]
impl ReplayCompletion for () {
    fn has_resource_stop(&self) -> bool {
        false
    }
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
#[implements("FR-145-AC-9")]
pub(crate) fn with_systems_accounted<R: ReplayCompletion>(
    request: &RefinementReplayRequest<'_, '_>,
    stopped: impl FnOnce(ReachedLimit) -> R,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<(R, Option<(u64, u64)>), ReplayRefusal> {
    crate::model_check::replay::poll_cancel(request.cancel)?;
    let declared = find_declared(
        &request.subject.concrete.package,
        &request.subject.refinement,
    )
    .map_err(|failure| {
        preparation_cancellation(&failure).map_or_else(
            || {
                ReplayRefusal::RefinementSubject(Box::new(ProtocolSystemsRefusal::Package(
                    Box::new(fsl_eval::simulation::model::PendingPackageForm::Preparation(failure)),
                )))
            },
            ReplayRefusal::Cancelled,
        )
    })?
    .ok_or_else(|| ReplayRefusal::UnknownRefinement {
        refinement: request.subject.refinement.clone(),
    })?;
    let refinement: &dyn RefinementRead = match &declared {
        Declared::Source(_, refinement) => refinement,
        Declared::Package(_, refinement) => refinement.as_ref(),
    };
    let abstract_world: &dyn RefinementWorld = match &declared {
        Declared::Source(package, _) => *package,
        Declared::Package(owner, _) => *owner,
    };
    let concrete = crate::certificate::subject::subject_simulation(&request.subject.concrete);
    crate::refinement::subject::with_refinement_abstract_world(
        refinement,
        &concrete,
        abstract_world,
        request.cancel,
        |world| with_world_accounted(request, refinement, &concrete, world, stopped, read),
    )
    .map_err(|refusal| ReplayRefusal::RefinementSubject(Box::new(refusal)))?
}

#[implements("FR-630-AC-12", "FR-630-AC-13")]
fn with_world_accounted<R: ReplayCompletion>(
    request: &RefinementReplayRequest<'_, '_>,
    refinement: &dyn RefinementRead,
    concrete: &fsl_eval::simulation::model::ModelSimulationRequest<'_>,
    abstract_world: &dyn RefinementWorld,
    stopped: impl FnOnce(ReachedLimit) -> R,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<(R, Option<(u64, u64)>), ReplayRefusal> {
    let opened = crate::refinement::subject::with_bound_systems(
        refinement,
        concrete,
        abstract_world,
        &request.subject,
        Some(request.limits.limits.max_states),
        |systems| read_opened(request, refinement, systems, read),
    );
    match opened {
        Ok(result) => result,
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialStateLimit(limit))) => Ok((
            stopped(ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: crate::certificate::timed_explore::widen(limit),
            }),
            None,
        )),
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop)))
            if !stop.is_internal_failure() && stop.limit.is_some() =>
        {
            let reached = match stop.limit {
                Some(ExpansionLimit::EvaluationMeter(counter)) => ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter { counter },
                    value: fsl_replay_base::model_check::limits::meter_bound(
                        &concrete.limits.meter,
                        counter,
                    ),
                },
                Some(ExpansionLimit::MaxCandidates) => ReachedLimit {
                    limit: ModelCheckLimit::MaxCandidates,
                    value: concrete.limits.expansion.max_candidates,
                },
                None => {
                    return Err(ReplayRefusal::RefinementSubject(Box::new(
                        ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop)),
                    )))
                }
            };
            Ok((stopped(reached), None))
        }
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Admission(failure))) => {
            Err(ReplayRefusal::Admission(*failure))
        }
        Err(refusal) => Err(ReplayRefusal::RefinementSubject(Box::new(refusal))),
    }
}

#[implements("FR-630-AC-12", "FR-630-AC-13")]
#[implements("FR-255-AC-30", "FR-255-AC-47")]
fn read_opened<R: ReplayCompletion>(
    request: &RefinementReplayRequest<'_, '_>,
    refinement: &dyn RefinementRead,
    mut systems: RefinementSystems<'_>,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<(R, Option<(u64, u64)>), ReplayRefusal> {
    crate::model_check::replay::poll_cancel(request.cancel)?;
    systems.concrete = systems
        .concrete
        .with_proof_bounds(&request.subject.concrete.proof_bounds);
    systems.abstract_system = systems
        .abstract_system
        .with_proof_bounds(&request.subject.concrete.proof_bounds);
    if let Some(binding) = &request.subject.concrete_protocol_binding {
        use crate::certificate::closure::{admit_capacity_rule, CapacityAdmissionRefusal};
        use crate::model_check::replay::{refused, ModelTraceRefusal};
        admit_capacity_rule(
            &systems.concrete,
            systems.concrete.input(),
            &binding.protocol,
            &binding.capacities,
            &binding.memory,
        )
        .map_err(|refusal| {
            refused(match refusal {
                CapacityAdmissionRefusal::Protocol(error) => ModelTraceRefusal::Protocol(error),
                CapacityAdmissionRefusal::NotSimulated(error) => {
                    ModelTraceRefusal::NotSimulated(Box::new(error))
                }
            })
        })?;
    }
    systems.concrete.cancel_plan_with(request.cancel);
    systems.abstract_system.cancel_plan_with(request.cancel);
    for protocol in systems
        .abstract_protocol
        .iter()
        .chain(&systems.concrete_protocol)
    {
        protocol_bound_replay_transitions(
            protocol,
            crate::certificate::timed_explore::widen(request.limits.limits.max_transitions),
        );
        if let Some(retained) = request.retained {
            protocol_share_replay_retained(protocol, retained);
        }
    }
    let result = match read(refinement, &systems) {
        Ok(result) => {
            if !result.has_resource_stop() {
                crate::model_check::replay::poll_cancel(request.cancel)?;
            }
            result
        }
        Err(error) => {
            if error.code() == fsl_foundation::diagnostic::Code::Cancelled {
                if let Some(cause) = request.cancel.tripped() {
                    return Err(ReplayRefusal::Cancelled(cause));
                }
            }
            return Err(error);
        }
    };
    let transitions = systems
        .abstract_protocol
        .iter()
        .chain(&systems.concrete_protocol)
        .map(protocol_replay_transitions)
        .reduce(|(max, used), (_, additional)| (max, used.saturating_add(additional)));
    Ok((result, transitions))
}

#[implements("FR-145-AC-1", "FR-145-AC-7")]
#[implements("FR-145-AC-9")]
pub(crate) fn with_systems<R: ReplayCompletion>(
    request: &RefinementReplayRequest<'_, '_>,
    stopped: impl FnOnce(ReachedLimit) -> R,
    read: impl FnOnce(&dyn RefinementRead, &RefinementSystems<'_>) -> Result<R, ReplayRefusal>,
) -> Result<R, ReplayRefusal> {
    with_systems_accounted(request, stopped, read).map(|(result, _)| result)
}

#[cfg(test)]
mod cancellation_tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;

    use super::*;
    use crate::refinement_cas::{cas_refines_counter, World, UNLIMITED};

    fn request<'p, 'r>(world: &'p World, cancel: &'r Cancel) -> RefinementReplayRequest<'p, 'r> {
        RefinementReplayRequest {
            cancel,
            subject: SimulationCertificateRequest {
                concrete: crate::certificate::subject::checked_subject(
                    &world.concrete_request(UNLIMITED),
                    Vec::new(),
                )
                .expect("the fixture retains its checked subject"),
                refinement: world.refinement().name().to_owned(),
                abstract_initial: crate::refinement::AbstractInitial::Snapshots(vec![
                    world.abstract_initial()
                ]),
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
            },
            limits: ModelCheckLimits::default(),
            retained: None,
        }
    }

    #[test]
    #[trace("FR-145-AC-9")]
    fn native_request_refuses_each_preexisting_original_cause_before_reading() {
        let world = World::new(&cas_refines_counter());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let request = request(&world, &cancel);
            with_systems(&request, |_| (), |_, _| Ok(())).expect("the live request opens");
            cancel.cancel(cause);
            assert!(matches!(
                with_systems(&request, |_| (), |_, _| panic!("cancelled admission must not read evidence")),
                Err(ReplayRefusal::Cancelled(found)) if found == cause
            ));
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }

    #[test]
    #[trace("FR-145-AC-9")]
    fn native_request_checks_the_original_handle_before_accepting_evidence() {
        let world = World::new(&cas_refines_counter());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original = Arc::new(OnceLock::<Cancel>::new());
            let reading = Arc::new(std::sync::atomic::AtomicBool::new(false));
            let observations = Arc::new(AtomicUsize::new(0));
            let watched = Arc::clone(&original);
            let read_started = Arc::clone(&reading);
            let observed = Arc::clone(&observations);
            let cancel = Cancel::observing(move || {
                observed.fetch_add(1, Ordering::SeqCst);
                if read_started.load(Ordering::SeqCst) {
                    watched
                        .get()
                        .expect("the caller installed its handle")
                        .cancel(cause);
                }
            });
            original
                .set(cancel.clone())
                .expect("one original caller handle");
            let request = request(&world, &cancel);
            let result = with_systems(
                &request,
                |_| (),
                |_, systems| {
                    assert_eq!(systems.concrete.plan_cancel_cause(), None);
                    reading.store(true, Ordering::SeqCst);
                    Ok(())
                },
            );
            assert!(matches!(result, Err(ReplayRefusal::Cancelled(found)) if found == cause));
            assert_eq!(cancel.tripped(), Some(cause));
            assert!(observations.load(Ordering::SeqCst) >= 3);
        }
    }

    #[test]
    #[trace("FR-145-AC-9")]
    fn native_admission_denial_does_not_poll_for_a_later_cancellation() {
        let world = World::new(&cas_refines_counter());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original = Arc::new(OnceLock::<Cancel>::new());
            let observations = Arc::new(AtomicUsize::new(0));
            let watched = Arc::clone(&original);
            let observed = Arc::clone(&observations);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::SeqCst) == 1 {
                    watched
                        .get()
                        .expect("the caller installed its handle")
                        .cancel(cause);
                }
            });
            original
                .set(cancel.clone())
                .expect("one original caller handle");
            let mut request = request(&world, &cancel);
            request.subject.concrete.limits.observation.document_bytes = 0;
            let result = with_systems(
                &request,
                |_| (),
                |_, _| panic!("native admission was denied"),
            );
            let error = result.expect_err("the native document byte bound denies admission");
            assert_eq!(
                error.code(),
                fsl_foundation::diagnostic::Code::StageLimitExceeded
            );
            assert_eq!(observations.load(Ordering::SeqCst), 1);
            assert_eq!(cancel.tripped(), None);
        }
    }

    #[test]
    #[trace("FR-145-AC-9")]
    fn native_read_denial_precedes_a_subsequently_observed_cancellation() {
        let world = World::new(&cas_refines_counter());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original = Arc::new(OnceLock::<Cancel>::new());
            let denied = Arc::new(std::sync::atomic::AtomicBool::new(false));
            let observations = Arc::new(AtomicUsize::new(0));
            let watched = Arc::clone(&original);
            let denial_observed = Arc::clone(&denied);
            let observed = Arc::clone(&observations);
            let cancel = Cancel::observing(move || {
                observed.fetch_add(1, Ordering::SeqCst);
                if denial_observed.load(Ordering::SeqCst) {
                    watched
                        .get()
                        .expect("the caller installed its handle")
                        .cancel(cause);
                }
            });
            original
                .set(cancel.clone())
                .expect("one original caller handle");
            let request = request(&world, &cancel);
            let mut after_denial = 0;
            let result = with_systems(
                &request,
                |_| (),
                |_, _| {
                    let mut simulation =
                        crate::certificate::subject::subject_simulation(&request.subject.concrete);
                    simulation.limits.observation.document_bytes = 0;
                    let failure = match fsl_eval::simulation::model::ModelSystem::new_with_cancel(
                        simulation, &cancel,
                    ) {
                        Ok(_) => panic!("the native document byte bound must deny admission"),
                        Err(failure) => failure,
                    };
                    denied.store(true, Ordering::SeqCst);
                    assert!(cancel.poll());
                    after_denial = observations.load(Ordering::SeqCst);
                    Err(ReplayRefusal::Admission(failure))
                },
            );
            let error = result.expect_err("the native resource refusal survives late cancellation");
            assert_eq!(
                error.code(),
                fsl_foundation::diagnostic::Code::StageLimitExceeded
            );
            assert_eq!(cancel.tripped(), Some(cause));
            assert_eq!(observations.load(Ordering::SeqCst), after_denial);
        }
    }

    #[test]
    #[trace("FR-145-AC-6", "FR-145-AC-9")]
    fn native_completed_work_stop_precedes_a_later_cancellation() {
        use fsl_eval::simulation::TransitionSystem;
        let world = World::new(&cas_refines_counter());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original = Arc::new(OnceLock::<Cancel>::new());
            let denied = Arc::new(std::sync::atomic::AtomicBool::new(false));
            let observations = Arc::new(AtomicUsize::new(0));
            let watched = Arc::clone(&original);
            let denial_observed = Arc::clone(&denied);
            let observed = Arc::clone(&observations);
            let cancel = Cancel::observing(move || {
                observed.fetch_add(1, Ordering::SeqCst);
                if denial_observed.load(Ordering::SeqCst) {
                    watched
                        .get()
                        .expect("the original caller handle")
                        .cancel(cause);
                }
            });
            original.set(cancel.clone()).expect("one original handle");
            let mut request = request(&world, &cancel);
            request.subject.concrete.limits.meter.work_units = 0;
            let mut after_denial = None;
            let result = with_systems(
                &request,
                crate::RefinementTraceSettlement::Stopped,
                |_, systems| {
                    let initial = systems
                        .concrete
                        .try_initial()
                        .expect("the actual source initial state admits");
                    let state = initial.first().expect("one initial state");
                    let stop = match systems.concrete.successors(state) {
                        Ok(_) => panic!("the original zero-work bound must stop actual expansion"),
                        Err(stop) => stop,
                    };
                    assert_eq!(
                        stop.limit,
                        Some(ExpansionLimit::EvaluationMeter(
                            filament_exact::LimitKind::WorkUnits
                        ))
                    );
                    denied.store(true, Ordering::SeqCst);
                    assert!(cancel.poll());
                    after_denial = Some(observations.load(Ordering::SeqCst));
                    Ok(crate::RefinementTraceSettlement::Stopped(ReachedLimit {
                        limit: ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits,
                        },
                        value: request.subject.concrete.limits.meter.work_units,
                    }))
                },
            )
            .expect("a completed native work stop is not replaced");
            assert!(matches!(
                result,
                crate::RefinementTraceSettlement::Stopped(ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter {
                        counter: filament_exact::LimitKind::WorkUnits,
                    },
                    value: 0
                })
            ));
            assert_eq!(cancel.tripped(), Some(cause));
            assert_eq!(Some(observations.load(Ordering::SeqCst)), after_denial);
        }
    }
}
