// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent pending-delivery and closure checks for a global protocol claim.

use super::*;
use fsl_eval::simulation::InitialStream as _;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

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
}

/// A complete absence, independently discovered witness, or original cut.
pub enum GlobalConformanceScan {
    /// Every reachable state was checked.
    Absent,
    /// An enabled Finish would leave an exactly-once delivery pending.
    Pending(Box<TemporalCounterexample<ProtocolTransition>>),
    /// Checking could not cover the system under the original resources.
    Stopped(StopRecord),
}

impl GlobalConformanceRequest<'_, '_> {
    #[implements("FR-1051-AC-43")]
    #[implements("FR-991-AC-5")]
    fn bind(&self, ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
        native_wire::global_original_stop(self.subject.model.reference_budget.as_ref())?;
        poll_cancel(ctx)?;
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
            SubjectPackage::Package(owner) => {
                match owner.input().protocol_definition(&self.subject.protocol) {
                    Some(fsl_eval::simulation::model::ProtocolDefinition::Package(form)) => owner
                        .package()
                        .node_key(form.protocol.clause(), ctx.bounds(), ctx.builder())
                        .map_err(|stop| stop_refusal(ctx, stop))?,
                    _ => None,
                }
            }
        }
        .ok_or_else(|| {
            refused(ModelTraceRefusal::Protocol(
                ProtocolRefusal::UnknownProtocol {
                    protocol: self.subject.protocol.clone(),
                },
            ))
        })?;
        let role =
            filament_exact::Role::construct("declaration".to_owned(), ctx.bounds(), ctx.builder())
                .map_err(|stop| stop_refusal(ctx, stop))?;
        let origin = filament_exact::Origin::construct(role, 0, ctx.bounds(), ctx.builder())
            .map_err(|stop| stop_refusal(ctx, stop))?;
        let expected = OccurrenceKey::new(node.clone(), origin);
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
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    request.bind(ctx)?;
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
    ctx: &mut EvalContext<'_>,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    let checked = pending_check(request, owner, ctx);
    match checked.map_err(|error| original_cancellation(ctx, error)) {
        Err(ReplayRefusal::Stopped(record))
            if matches!(record.cause, StopCause::Cancelled | StopCause::Deadline) =>
        {
            match ctx.bounds().cancel().tripped() {
                Some(source) => Ok(GlobalConformanceScan::Stopped(
                    StopRecord::from_kernel(
                        filament_exact::Stop::Cancelled { cause: source },
                        "storage.workspace_bytes",
                    )
                    .expect("cancellation is a common stop record"),
                )),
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
    ctx: &mut EvalContext<'_>,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    request.bind(ctx)?;
    if !request.premises()?.0 {
        return Ok(GlobalConformanceScan::Absent);
    }
    let subject = crate::certificate::subject::protocol_subject(request.subject, &*ctx)
        .map_err(|stop| stop_refusal(ctx, stop))?;
    let model = ModelSystem::new(subject.model.simulation.clone(), ctx)
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(
            &request.subject.model.proof_bounds,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|stop| stop_refusal(ctx, stop))?
        .with_identity_limits(request.limits.identity);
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
            &crate::certificate::closure::new_protocol_system(model, &subject, Sc, None, ctx)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            request,
            owner,
            ctx,
        ),
        SubjectMemory::Tso(memory) => scan(
            &crate::certificate::closure::new_protocol_system(model, &subject, memory, None, ctx)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            request,
            owner,
            ctx,
        ),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            scan(
                &crate::certificate::closure::new_protocol_system(
                    model, &subject, memory, None, ctx,
                )
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
                request,
                owner,
                ctx,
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
    ctx: &mut EvalContext<'_>,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    let mut states = Vec::new();
    let mut queue = Vec::new();
    let mut seen = Vec::new();
    let mut held = ctx
        .builder()
        .reserve(0)
        .map_err(|stop| stop_refusal(ctx, stop))?;
    let mut initials = system.initial_iter();
    let mut initial = 0usize;
    while let Some(state) = initials.next_with(ctx) {
        poll_cancel(ctx)?;
        let state = state.map_err(|refusal| refused(ModelTraceRefusal::Protocol(refusal)))?;
        let key = native_wire::global_state_key(system, &state, ctx)?;
        if !seen.contains(&key) {
            reserve(&mut seen, &mut held, ctx)?;
            seen.push(key);
            let index = states.len();
            reserve(&mut states, &mut held, ctx)?;
            states.push(Reached {
                initial,
                state,
                parent: None,
            });
            reserve(&mut queue, &mut held, ctx)?;
            queue.push(index);
        }
        initial += 1;
    }
    let mut expanded = 0usize;
    let mut transitions = 0usize;
    let mut queued = 0;
    while let Some(&index) = queue.get(queued) {
        queued += 1;
        if let Some(source) = ctx.bounds().cancel().cause() {
            return Ok(GlobalConformanceScan::Stopped(
                StopRecord::from_kernel(
                    filament_exact::Stop::Cancelled { cause: source },
                    "storage.workspace_bytes",
                )
                .expect("cancellation is a common stop record"),
            ));
        }
        if expanded == request.limits.limits.max_states {
            return cut(
                owner,
                ModelCheckLimit::MaxStates,
                u64::try_from(request.limits.limits.max_states).unwrap_or(u64::MAX),
                expanded.saturating_add(1),
            );
        }
        expanded += 1;
        let (expansion, _) = system
            .successors_bounded(&states[index].state, ctx)
            .map_err(ReplayRefusal::NativeExpansion)?;
        if system.has_pending_exactly_once_delivery(&states[index].state)
            && expansion
                .successors
                .iter()
                .any(|(transition, _)| transition.kind() == StepKind::Finish)
        {
            let mut prefix_nodes = 0u64;
            let mut cursor = index;
            while let Some((parent, _)) = &states[cursor].parent {
                prefix_nodes = prefix_nodes.saturating_add(1);
                cursor = *parent;
            }
            owner
                .admit_projected_nodes(prefix_nodes.saturating_add(1))
                .map_err(ReplayRefusal::OutputAdmission)?;
            let mut prefix = Vec::new();
            let mut cursor = index;
            while let Some((parent, step)) = &states[cursor].parent {
                reserve(&mut prefix, &mut held, ctx)?;
                prefix.push(
                    step.copy_within(ctx.bounds(), ctx.builder())
                        .map_err(|stop| stop_refusal(ctx, stop))?,
                );
                cursor = *parent;
            }
            prefix.reverse();
            return Ok(GlobalConformanceScan::Pending(Box::new(
                TemporalCounterexample {
                    initial_state: states[index].initial,
                    prefix,
                    over_binding: Some(retain_binding(&request.subject.over, &mut held, ctx)?),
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
                return cut(
                    owner,
                    ModelCheckLimit::MaxTransitions,
                    u64::try_from(request.limits.limits.max_transitions).unwrap_or(u64::MAX),
                    transitions.saturating_add(1),
                );
            }
            transitions += 1;
            let key = native_wire::global_state_key(system, &state, ctx)?;
            if !seen.contains(&key) {
                reserve(&mut seen, &mut held, ctx)?;
                let post_state = key.clone();
                seen.push(key);
                let next = states.len();
                let initial = states[index].initial;
                reserve(&mut states, &mut held, ctx)?;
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
                reserve(&mut queue, &mut held, ctx)?;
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
    held: &mut filament_exact::StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<ModelInstance, ReplayRefusal> {
    #[implements("FR-1051-AC-43")]
    fn text(
        value: &str,
        held: &mut filament_exact::StorageLease,
        ctx: &EvalContext<'_>,
    ) -> Result<String, ReplayRefusal> {
        super::reserve_scratch(ctx, held, value.len())?;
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
            package: text(&binding.population.package, held, ctx)?,
            node: text(&binding.population.node, held, ctx)?,
        },
        key: text(&binding.key, held, ctx)?,
    })
}

fn cut(
    owner: &mut OutputAdmission,
    limit: ModelCheckLimit,
    bound: u64,
    needed: usize,
) -> Result<GlobalConformanceScan, ReplayRefusal> {
    owner
        .admit_projected_nodes(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    Ok(GlobalConformanceScan::Stopped(limit.stop_record(
            bound,
            Some(fsl_foundation::stop_record::StopNeeded {
                amount: filament_exact::Needed::Exact(
                    u64::try_from(needed).unwrap_or(u64::MAX),
                ),
                unit: fsl_foundation::stop_record::StopUnit::Count,
            }),
        )))
}

fn reserve<T>(
    values: &mut Vec<T>,
    held: &mut filament_exact::StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    if values.len() < values.capacity() {
        return Ok(());
    }
    let requested = std::mem::size_of::<T>();
    super::reserve_scratch(ctx, held, requested)?;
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
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let replayed = replay_original_global(request, payload, ctx);
    replayed.map_err(|error| original_cancellation(ctx, error))
}

#[implements("FR-1051-AC-43", "FR-991-AC-5")]
fn replay_original_global(
    request: &GlobalConformanceRequest<'_, '_>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    request.bind(ctx)?;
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
    let subject = crate::certificate::subject::protocol_subject(request.subject, &*ctx)
        .map_err(|stop| stop_refusal(ctx, stop))?;
    let model = ModelSystem::new(subject.model.simulation.clone(), ctx)
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(
            &request.subject.model.proof_bounds,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|stop| stop_refusal(ctx, stop))?
        .with_identity_limits(request.limits.identity);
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
            &crate::certificate::closure::new_protocol_system(model, &subject, Sc, None, ctx)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            payload,
            ctx,
        ),
        SubjectMemory::Tso(memory) => replay_in(
            &crate::certificate::closure::new_protocol_system(model, &subject, memory, None, ctx)
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
            payload,
            ctx,
        ),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            replay_in(
                &crate::certificate::closure::new_protocol_system(
                    model, &subject, memory, None, ctx,
                )
                .map_err(built)?
                .with_channel_message_bound(messages)
                .with_max_live_instances(live),
                payload,
                ctx,
            )
        }
    }
}

#[implements("FR-991-AC-5")]
fn replay_in<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    refuse_closure_alphabet(payload)?;
    send_records_in_place(payload)?;
    let (positions, steps) = replay_prefix_with_key(
        system,
        payload,
        &PROTOCOL_STEPS,
        &mut |step, _, transition, _| Ok(Some((PROTOCOL_STEPS.not_enabled)(step, transition))),
        &mut |state, ctx| native_wire::global_state_key(system, state, ctx),
        ctx,
    )?
    .map_err(ReplayRefusal::NativeExpansion)?;
    poll_cancel(ctx)?;
    if !payload.fairness.is_empty() {
        return Err(refused(ModelTraceRefusal::ProtocolFairnessSet {
            payload: payload.fairness.clone(),
            recompiled: Vec::new(),
        }));
    }
    if let Some(lasso) = &payload.lasso {
        close_loop(system, &positions, lasso, ctx)?;
        let states = loop_states_stopped(system, payload, &positions, lasso, ctx)?
            .map_err(ReplayRefusal::NativeExpansion)?;
        if let Some(constraint) = unfair_member(system, &states, lasso, &[])? {
            return Err(refused(ModelTraceRefusal::UnfairProtocolLasso {
                constraint: Box::new(constraint),
            }));
        }
    }
    let last = positions
        .last()
        .ok_or_else(|| fault("global-replay-has-initial-state"))?;
    let (expansion, cut) = system
        .successors_bounded(&last.state, ctx)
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
                let class =
                    SubjectSystem::terminal_class(system, &last.state, &expansion, cut, ctx)
                        .map_err(ReplayRefusal::NativeExpansion)?;
                match class {
                    TerminalClass::Deadlocked => {
                        let replayed = steps.iter().collect::<Vec<_>>();
                        let blocked = system
                            .blocked(&last.state, &replayed, ctx)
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
    poll_cancel(ctx)?;
    Ok(ModelTraceReplayResult {
        settlement,
        hints: Vec::new(),
        terminals: system.model().input().terminal_keys(),
    })
}
