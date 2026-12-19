// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent pending-delivery and closure checks for a global protocol claim.

use super::*;
use ix_trace_rs::implements;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit, ReachedLimit};

/// The actual global-conformance selection, distinct from a deadlock item.
pub struct GlobalConformanceRequest<'p, 'r> {
    /// The one checked protocol owner and original native bindings.
    pub subject: &'r crate::certificate::subject::ProtocolCheckSubject<'p>,
    /// The checked protocol occurrence requested as global conformance.
    pub claim: &'r OccurrenceKey,
    /// The original admitted capability, not the subordinate deadlock item.
    pub kind: filament_checked::model::capability::Capability,
    /// The original run selection; derived deadlock is a different item.
    pub item_kind: fsl_route::request::ItemKind,
    /// Original exploration and identity ceilings.
    pub limits: &'r crate::ModelCheckLimits,
    /// Original replay input and step ceilings.
    pub replay_limits: ReplayLimits,
    /// Original memory and instance bounds.
    pub max_store_buffer: Option<u64>,
    /// Original channel bound.
    pub max_messages: Option<u64>,
    /// Original live-instance bound.
    pub max_live_instances: Option<u64>,
    /// The route's execution context: value bounds, cancellation and storage.
    pub exec: &'r Exec<'r>,
}

/// A complete absence, independently discovered witness, or original cut.
pub enum GlobalConformanceScan {
    /// Every reachable state was checked.
    Absent,
    /// An enabled Finish would leave an exactly-once delivery pending.
    Pending(Box<TemporalCounterexample<ProtocolTransition>>),
    /// Checking could not cover the system under the original resources.
    Stopped {
        /// Original limit or cancellation cause.
        cause: IncompleteCause,
        /// The exact bound that was reached, if any.
        limit: Option<ReachedLimit>,
    },
}

impl GlobalConformanceRequest<'_, '_> {
    #[implements("FR-1051-AC-43")]
    #[implements("FR-991-AC-5")]
    fn bind(&self) -> Result<(), ReplayRefusal> {
        native_wire::global_original_stop(self.subject.model.reference_budget.as_ref())?;
        poll_cancel(self.exec)?;
        if self.kind != filament_checked::model::capability::Capability::GlobalConformance
            || self.item_kind != fsl_route::request::ItemKind::Formula
        {
            return Err(ReplayRefusal::Request(
                crate::request::ReplayRequestRefusal::AdmissionMismatch,
            ));
        }
        let node = match self.subject.model.package {
            SubjectPackage::Source { package, .. } => package
                .checked()
                .protocol_node_keys(&self.subject.protocol)
                .and_then(|keys| keys.clause())
                .cloned(),
            SubjectPackage::Package(owner) => owner
                .input()
                .protocol_definition(&self.subject.protocol)
                .and_then(|definition| match definition {
                    fsl_eval::simulation::model::ProtocolDefinition::Package(form) => {
                        owner.package().node_key(form.protocol.clause())
                    }
                    _ => None,
                }),
        }
        .ok_or_else(|| {
            refused(ModelTraceRefusal::Protocol(
                ProtocolRefusal::UnknownProtocol {
                    protocol: self.subject.protocol.clone(),
                },
            ))
        })?;
        let expected = OccurrenceKey::new(
            node.clone(),
            filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
        );
        if self.claim != &expected {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: self.claim.node().clone(),
                occurrence_key: Box::new(self.claim.clone()),
                expected_node: node,
                expected_key: Box::new(expected),
            }));
        }
        Ok(())
    }

    #[implements("FR-1051-AC-43")]
    fn premises(&self) -> Result<(bool, bool), ReplayRefusal> {
        let simulation = crate::certificate::subject::subject_simulation(&self.subject.model);
        match simulation.input.protocol_definition(&self.subject.protocol) {
            Some(fsl_eval::simulation::model::ProtocolDefinition::Source(protocol)) => Ok((
                protocol.channels().iter().any(|channel| channel.delivery() == filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise),
                !protocol.requirements().is_empty(),
            )),
            Some(fsl_eval::simulation::model::ProtocolDefinition::Package(protocol)) => {
                let mut pending = false;
                for channel in &protocol.channels {
                    let delivery = fsl_package_read::protocol_view::delivery(channel).map_err(|_| fault("admitted-channel-delivery"))?;
                    pending |= delivery == fsl_package_read::protocol_view::Delivery::ExactlyOncePremise;
                }
                Ok((pending, !protocol.protocol.requirements().is_empty()))
            }
            None => Err(refused(ModelTraceRefusal::Protocol(ProtocolRefusal::UnknownProtocol { protocol: self.subject.protocol.clone() }))),
        }
    }
}

/// Whether other global premises remain outside the closure certificate check.
///
/// # Errors
/// Refuses an unresolved checked protocol rather than certifying it.
#[implements("FR-1051-AC-43")]
pub fn global_conformance_has_unchecked_premises(
    request: &GlobalConformanceRequest<'_, '_>,
) -> Result<bool, ReplayRefusal> {
    request.bind()?;
    request
        .premises()
        .map(|(pending, temporal)| pending || temporal)
}

/// Check every reachable state for a global pending-at-Finish violation.
///
/// # Errors
/// Preserves the original native admission, expansion and keying refusal.
#[implements("FR-1051-AC-43", "FR-896-AC-13", "FR-896-AC-14")]
pub fn check_global_conformance_pending(
    request: &GlobalConformanceRequest<'_, '_>,
    owner: &mut OutputAdmission,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    match pending_check(request, owner)
        .map_err(|error| original_cancellation(request.exec, error))
    {
        Err(ReplayRefusal::Stopped(record))
            if matches!(record.cause, StopCause::Cancelled | StopCause::Deadline) =>
        {
            match request.exec.bounds().cancel().tripped() {
                Some(source) => Ok(GlobalConformanceScan::Stopped {
                    cause: IncompleteCause::Cancelled { source },
                    limit: None,
                }),
                None => Err(ReplayRefusal::Stopped(record)),
            }
        }
        result => result,
    }
}

/// Cancellation at a native admission or expansion poll is the same original cut.
#[implements("FR-1051-AC-43", "FR-896-AC-13", "FR-896-AC-14")]
fn pending_check(
    request: &GlobalConformanceRequest<'_, '_>,
    owner: &mut OutputAdmission,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    request.bind()?;
    if !request.premises()?.0 {
        return Ok(GlobalConformanceScan::Absent);
    }
    let subject = crate::certificate::subject::protocol_subject(request.subject);
    let model = ModelSystem::new_with_cancel(subject.model.simulation.clone(), request.exec.bounds().cancel())
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&request.subject.model.proof_bounds)
        .with_identity_limits(request.limits.identity);
    model.cancel_plan_with(request.exec.bounds().cancel());
    let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
    let live = live_instance_bound(request.max_live_instances);
    let messages = request
        .max_messages
        .unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    match SubjectMemory::of(
        &subject.memory,
        request.max_store_buffer,
        request.max_messages,
    ) {
        SubjectMemory::Sc => scan(
            &crate::certificate::closure::new_protocol_system(model, &subject, Sc, None)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            request,
            owner,
        ),
        SubjectMemory::Tso(memory) => scan(
            &crate::certificate::closure::new_protocol_system(model, &subject, memory, None)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            request,
            owner,
        ),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            scan(
                &crate::certificate::closure::new_protocol_system(model, &subject, memory, None)
                    .map_err(built)?
                    .with_channel_message_bound(messages)
                    .with_max_live_instances(live),
                request,
                owner,
            )
        }
    }
}

struct Reached<S> {
    initial: usize,
    state: S,
    parent: Option<(usize, ModelStep<ProtocolTransition>)>,
}

#[implements("FR-1051-AC-43", "FR-896-AC-13", "FR-896-AC-14")]
fn scan<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    request: &GlobalConformanceRequest<'_, '_>,
    owner: &mut OutputAdmission,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    let mut states = Vec::new();
    let mut queue = Vec::new();
    let mut seen = Vec::new();
    for (initial, state) in system.initial_iter().enumerate() {
        poll_cancel(request.exec)?;
        let state = state.map_err(|refusal| refused(ModelTraceRefusal::Protocol(refusal)))?;
        let key = native_wire::global_state_key(system, &state, request.exec)?;
        if !seen.contains(&key) {
            reserve(&mut seen, owner)?;
            seen.push(key);
            let index = states.len();
            reserve(&mut states, owner)?;
            states.push(Reached {
                initial,
                state,
                parent: None,
            });
            reserve(&mut queue, owner)?;
            queue.push(index);
        }
    }
    let mut expanded = 0usize;
    let mut transitions = 0usize;
    let mut queued = 0;
    while let Some(&index) = queue.get(queued) {
        queued += 1;
        if let Some(source) = request.exec.bounds().cancel().cause() {
            return Ok(GlobalConformanceScan::Stopped {
                cause: IncompleteCause::Cancelled { source },
                limit: None,
            });
        }
        if expanded == request.limits.limits.max_states {
            return Ok(cut(ModelCheckLimit::MaxStates, expanded));
        }
        expanded += 1;
        owner
            .admit_work(1)
            .map_err(ReplayRefusal::OutputAdmission)?;
        let (expansion, _) = system
            .successors_bounded(&states[index].state)
            .map_err(ReplayRefusal::NativeExpansion)?;
        if system.has_pending_exactly_once_delivery(&states[index].state)
            && expansion
                .successors
                .iter()
                .any(|(transition, _)| transition.kind() == StepKind::Finish)
        {
            let mut prefix = Vec::new();
            let mut cursor = index;
            while let Some((parent, step)) = &states[cursor].parent {
                reserve(&mut prefix, owner)?;
                prefix.push(step.clone());
                cursor = *parent;
            }
            prefix.reverse();
            return Ok(GlobalConformanceScan::Pending(Box::new(
                TemporalCounterexample {
                    initial_state: states[index].initial,
                    prefix,
                    over_binding: Some(retain_binding(&request.subject.over, owner)?),
                    fairness: Vec::new(),
                    kind: CounterexampleKind::Deadlock,
                    lasso: None,
                    blocked: Vec::new(),
                    refinement: None,
                    final_delay: None,
                    closure_stutters: Vec::new(),
                },
            )));
        }
        for (transition, state) in expansion.successors {
            if transitions == request.limits.limits.max_transitions {
                return Ok(cut(ModelCheckLimit::MaxTransitions, transitions));
            }
            transitions += 1;
            let key = native_wire::global_state_key(system, &state, request.exec)?;
            if !seen.contains(&key) {
                reserve(&mut seen, owner)?;
                let post_state = key.clone();
                seen.push(key);
                let next = states.len();
                let initial = states[index].initial;
                reserve(&mut states, owner)?;
                states.push(Reached {
                    initial,
                    state,
                    parent: Some((
                        index,
                        ModelStep {
                            transition,
                            post_state,
                            delay: None,
                        },
                    )),
                });
                reserve(&mut queue, owner)?;
                queue.push(next);
            }
        }
    }
    Ok(GlobalConformanceScan::Absent)
}

/// Retain the native instance in the witness under the same output owner.
#[implements("FR-1051-AC-43")]
fn retain_binding(
    binding: &ModelInstance,
    owner: &mut OutputAdmission,
) -> Result<ModelInstance, ReplayRefusal> {
    #[implements("FR-1051-AC-43")]
    fn text(value: &str, owner: &mut OutputAdmission) -> Result<String, ReplayRefusal> {
        owner
            .admit_work(u64::try_from(value.len()).unwrap_or(u64::MAX))
            .map_err(ReplayRefusal::OutputAdmission)?;
        owner
            .admit_output_materialization(value.len())
            .map_err(ReplayRefusal::OutputAdmission)?;
        let mut retained = String::new();
        retained.try_reserve_exact(value.len()).map_err(|_| {
            ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                requested: value.len(),
            }
        })?;
        retained.push_str(value);
        Ok(retained)
    }
    Ok(ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: text(&binding.population.package, owner)?,
            node: text(&binding.population.node, owner)?,
        },
        key: text(&binding.key, owner)?,
    })
}

fn cut(limit: ModelCheckLimit, value: usize) -> GlobalConformanceScan {
    GlobalConformanceScan::Stopped {
        cause: IncompleteCause::ResourceExhausted,
        limit: Some(ReachedLimit {
            limit,
            value: u64::try_from(value).unwrap_or(u64::MAX),
        }),
    }
}

fn reserve<T>(values: &mut Vec<T>, owner: &mut OutputAdmission) -> Result<(), ReplayRefusal> {
    let requested = std::mem::size_of::<T>();
    owner
        .admit_output_materialization(requested)
        .map_err(ReplayRefusal::OutputAdmission)?;
    values
        .try_reserve_exact(1)
        .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })
}

/// Independently replay a global refutation without source text. Pending at
/// enabled Finish is checked here, never added to ordinary deadlock replay.
///
/// # Errors
/// Preserves the original native admission, step, state-key and resource refusal.
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
#[implements("FR-991-AC-5")]
pub fn replay_global_conformance(
    request: &GlobalConformanceRequest<'_, '_>,
    payload: &TemporalCounterexample<ProtocolTransition>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_original_global(request, payload)
        .map_err(|error| original_cancellation(request.exec, error))
}

#[implements("FR-1051-AC-43", "FR-991-AC-5")]
fn replay_original_global(
    request: &GlobalConformanceRequest<'_, '_>,
    payload: &TemporalCounterexample<ProtocolTransition>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    request.bind()?;
    if payload
        .over_binding
        .as_ref()
        .is_some_and(|over| over != &request.subject.over)
    {
        return Err(refused(ModelTraceRefusal::OverBinding));
    }
    crate::bounds::BoundExceeded::check(payload.measured_bytes(), request.replay_limits).map_err(
        |bound| ReplayRefusal::Request(crate::request::ReplayRequestRefusal::BoundExceeded(bound)),
    )?;
    let subject = crate::certificate::subject::protocol_subject(request.subject);
    let model = ModelSystem::new_with_cancel(subject.model.simulation.clone(), request.exec.bounds().cancel())
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&request.subject.model.proof_bounds)
        .with_identity_limits(request.limits.identity);
    model.cancel_plan_with(request.exec.bounds().cancel());
    let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
    let live = live_instance_bound(request.max_live_instances);
    let messages = request
        .max_messages
        .unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    match SubjectMemory::of(
        &subject.memory,
        request.max_store_buffer,
        request.max_messages,
    ) {
        SubjectMemory::Sc => replay_in(
            &crate::certificate::closure::new_protocol_system(model, &subject, Sc, None)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            payload,
            request.exec,
        ),
        SubjectMemory::Tso(memory) => replay_in(
            &crate::certificate::closure::new_protocol_system(model, &subject, memory, None)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            payload,
            request.exec,
        ),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            replay_in(
                &crate::certificate::closure::new_protocol_system(model, &subject, memory, None)
                    .map_err(built)?
                    .with_channel_message_bound(messages)
                    .with_max_live_instances(live),
                payload,
                request.exec,
            )
        }
    }
}

#[implements("FR-991-AC-5")]
fn replay_in<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    exec: &Exec<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    refuse_closure_alphabet(payload)?;
    send_records_in_place(payload)?;
    let (positions, steps) = replay_prefix_with_key(
        system,
        payload,
        &PROTOCOL_STEPS,
        |step, _, transition| Some((PROTOCOL_STEPS.not_enabled)(step, transition)),
        |state| native_wire::global_state_key(system, state, exec),
    )?
    .map_err(ReplayRefusal::NativeExpansion)?;
    poll_cancel(exec)?;
    if !payload.fairness.is_empty() {
        return Err(refused(ModelTraceRefusal::ProtocolFairnessSet {
            payload: payload.fairness.clone(),
            recompiled: Vec::new(),
        }));
    }
    if let Some(lasso) = &payload.lasso {
        close_loop(system, &positions, lasso.clone())?;
        let states = loop_states_stopped(system, payload, &positions, lasso.clone())?
            .map_err(ReplayRefusal::NativeExpansion)?;
        if let Some(constraint) = unfair_member(system, &states, lasso.clone(), &[])? {
            return Err(refused(ModelTraceRefusal::UnfairProtocolLasso {
                constraint: Box::new(constraint),
            }));
        }
    }
    let last = positions
        .last()
        .ok_or_else(|| fault("global-replay-has-initial-state"))?;
    let (expansion, cut) = system
        .successors_bounded(&last.state)
        .map_err(ReplayRefusal::NativeExpansion)?;
    let pending = matches!(payload.kind, CounterexampleKind::Deadlock)
        && payload.lasso.is_none()
        && system.has_pending_exactly_once_delivery(&last.state)
        && expansion
            .successors
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Finish);
    let settlement = if pending && payload.blocked.is_empty() {
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: None,
        }
    } else {
        match payload.kind {
            CounterexampleKind::Deadlock => {
                let class = SubjectSystem::terminal_class(system, &last.state, &expansion, cut)
                    .map_err(ReplayRefusal::NativeExpansion)?;
                match class {
                    TerminalClass::Deadlocked => {
                        let replayed = steps.iter().collect::<Vec<_>>();
                        let blocked = system
                            .blocked(&last.state, &replayed)
                            .map_err(ReplayRefusal::NativeExpansion)?;
                        if blocked == payload.blocked {
                            ModelTraceObservation::Reproduced {
                                value: ModelTraceValue::Truth(false),
                                trace_position: payload.trace_position(),
                            }
                        } else {
                            disagrees(filament_semantic_value::catalog::Category::Violation)
                        }
                    }
                    TerminalClass::Undefined { model, cause } => {
                        ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Undefined(UndefinedEvaluation {
                                site: UndefinedSite {
                                    position: position_of(positions.len() - 1),
                                    state_key: last.state_key.clone(),
                                    locus: UndefinedLocus::Terminal(model),
                                    transition: None,
                                    time: None,
                                },
                                cause,
                            }),
                            trace_position: payload.trace_position(),
                        }
                    }
                    TerminalClass::NotTerminal | TerminalClass::Intended => {
                        disagrees(filament_semantic_value::catalog::Category::Success)
                    }
                    TerminalClass::Undecided { .. } => no_value(),
                }
            }
            _ => disagrees(filament_semantic_value::catalog::Category::Success),
        }
    };
    poll_cancel(exec)?;
    Ok(ModelTraceReplayResult {
        settlement,
        hints: Vec::new(),
        terminals: system.model().input().terminal_keys(),
    })
}
