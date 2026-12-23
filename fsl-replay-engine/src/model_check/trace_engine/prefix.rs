// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer reconstruction of the supplied untimed transition sequence.

use super::{fault, refused};
use crate::execute::ReplayRefusal;
use filament_exact::{StorageBudget, StorageLease};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolTransition,
};
use fsl_eval::simulation::{
    Expansion, ExpansionFailure, StateKey, SubjectSystem, TransitionSystem,
};
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal;
use ix_trace_rs::implements;

/// One replayed position: its state and state key.
pub(crate) struct Position<State = ModelSimState> {
    pub(crate) state: State,
    pub(crate) state_key: fsl_eval::simulation::StateKey,
}

/// One expansion of a subject's state.
type SubjectExpansion<S> = Expansion<
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    fsl_eval::simulation::model::ModelFinding,
>;

/// The successors of `state`, or the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "an expansion or its stop, or a refusal"
)]
pub(super) fn expand<S: SubjectSystem>(
    system: &S,
    state: &S::State,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<SubjectExpansion<S>, ExpansionFailure>, ReplayRefusal> {
    match system.successors(state, ctx) {
        Ok(expansion) => Ok(Ok(expansion)),
        Err(stop) if stop.is_internal_failure() => Err(fault("model-expansion")),
        Err(stop) => Ok(Err(stop)),
    }
}

pub(super) struct StepRules<T, Stop = ExpansionFailure> {
    finding_stop: fn(&[fsl_eval::simulation::model::ModelFinding]) -> Option<Stop>,
    same_identity: fn(&T, &T) -> bool,
    not_enabled: fn(usize, &T) -> ModelTraceRefusal,
    result: fn(usize, &T, &T) -> Option<ModelTraceRefusal>,
}

/// The rules of a model step.
pub(super) const MODEL_STEPS: StepRules<ModelTransition> = StepRules {
    finding_stop: |_| None,
    same_identity: same_source_transition,
    not_enabled: model_not_enabled,
    result: |_, _, _| None,
};

/// Only a producer protocol prefix checks value or storage stops carried as
/// findings, and reserves its retained positions.
pub(super) enum ProtocolStop {
    Expansion(ExpansionFailure),
    Stopped(fsl_foundation::stop_record::StopRecord),
    Kernel(filament_exact::Stop),
}

impl From<ExpansionFailure> for ProtocolStop {
    #[implements("FR-941-AC-16")]
    fn from(stop: ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}

/// The rules of a protocol step.
pub(super) const PROTOCOL_STEPS: StepRules<ProtocolTransition, ProtocolStop> = StepRules {
    finding_stop: |findings| {
        fsl_eval::simulation::model::ModelSystem::finite_replay_denial(findings)
            .map(ProtocolStop::Stopped)
    },
    // Transition equality omits the actor, which the typed prefix also supplies.
    same_identity: |actual, supplied| actual.actor() == supplied.actor() && actual == supplied,
    not_enabled: protocol_not_enabled,
    result: protocol_result,
};

/// A finite protocol producer consumes each visited root's construction
/// result before advancing, including when the supplied prefix is empty.
#[implements("FR-941-AC-16")]
pub(super) fn protocol_initial<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    index: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<ProtocolState<M>, ProtocolStop>, ReplayRefusal> {
    match system.finite_replay_initial(index, ctx) {
        Err(ProtocolRefusal::Stopped(stop)) => Ok(Err(ProtocolStop::Stopped(stop))),
        Err(refusal) => Err(refused(ModelTraceRefusal::Protocol(refusal))),
        Ok(Err(count)) => Err(refused(ModelTraceRefusal::InitialState { index, count })),
        Ok(Ok(state)) => Ok(Ok(state)),
    }
}

/// The model route still validates the complete set of initial states.
#[implements("FR-330-AC-16")]
pub(super) fn model_initial<S: SubjectSystem>(
    system: &S,
    index: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<S::State, ExpansionFailure>, ReplayRefusal> {
    let initial = system
        .try_initial(ctx)
        .map_err(|error| refused(ModelTraceRefusal::Protocol(error.into())))?;
    let count = initial.len();
    initial
        .into_iter()
        .nth(index)
        .map(Ok)
        .ok_or_else(|| refused(ModelTraceRefusal::InitialState { index, count }))
}

/// Protocol reconstruction reserves its retained positions in the route's
/// builder storage before each growth, on one lease the caller holds while
/// the positions live. The model route keeps its own canonical keys and
/// ordinary vector growth.
pub(super) struct Reconstruction<S: SubjectSystem, Stop> {
    lease: StorageLease,
    dynamic: fn(&S, &S::State, &EvalContext<'_>) -> Result<usize, filament_exact::Stop>,
    denied: fn(filament_exact::Stop) -> Stop,
}

#[implements("FR-941-AC-16")]
pub(super) fn protocol_storage<'s, M: MemoryModel>(
    storage: &StorageBudget,
) -> Result<Reconstruction<ProtocolSystem<'s, M>, ProtocolStop>, ProtocolStop> {
    Ok(Reconstruction {
        lease: storage.reserve(0).map_err(ProtocolStop::Kernel)?,
        // The position slot already includes the state itself. Its newly
        // owned instance records and memory component survive expansion.
        dynamic: |system, state, ctx| {
            Ok(state
                .retained_bytes(system.memory(), ctx.bounds(), ctx.builder())?
                .saturating_sub(std::mem::size_of_val(state))
                .saturating_add(
                    state
                        .over()
                        .checked_retained_bytes(ctx.bounds(), ctx.builder())?,
                ))
        },
        denied: ProtocolStop::Kernel,
    })
}

impl<S: SubjectSystem, Stop> Reconstruction<S, Stop> {
    /// Reserve `bytes` more retained storage before the growth they fund.
    #[implements("FR-941-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), Stop> {
        let more = u64::try_from(bytes).unwrap_or(u64::MAX);
        let total = self.lease.bytes().saturating_add(more);
        self.lease.resize(total).map_err(self.denied)
    }

    /// Reserve what `state` newly retains, and `extra` bytes with it, before
    /// the growth that keeps it; a stop of measuring it is the reservation's.
    #[implements("FR-941-AC-16")]
    fn reserve_state(
        &mut self,
        system: &S,
        state: &S::State,
        extra: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<(), Stop> {
        let bytes = (self.dynamic)(system, state, ctx).map_err(self.denied)?;
        self.reserve(bytes.saturating_add(extra))
    }
}

/// Newly retained canonical keys of a protocol root or unmatched candidate.
#[implements("FR-941-AC-16")]
fn key_bytes(key: &StateKey) -> usize {
    StateKey::storage_layout()
        .size()
        .saturating_add(key.as_bytes().len())
}

#[allow(
    clippy::type_complexity,
    reason = "a replay or the stop of an expansion, or a refusal"
)]
#[implements("FR-941-AC-16")]
pub(super) fn replay_prefix_stopped<S: SubjectSystem, Stop: From<ExpansionFailure>>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId, Stop>,
    select_initial: impl FnOnce(
        &S,
        usize,
        &mut EvalContext<'_>,
    ) -> Result<Result<S::State, Stop>, ReplayRefusal>,
    mut funding: Option<&mut Reconstruction<S, Stop>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Vec<Position<S::State>>, Stop>, ReplayRefusal> {
    super::checkpoint(ctx)?;
    if let Some(step) = payload.prefix.iter().position(|step| step.delay.is_some()) {
        return Err(refused(ModelTraceRefusal::UntimedDelay {
            step: Some(step),
        }));
    }
    if payload.final_delay.is_some() {
        return Err(refused(ModelTraceRefusal::UntimedDelay { step: None }));
    }
    // The initial position and one successor per step survive until the
    // temporal read. Admit their slots before reconstructing even the root.
    let count = payload.prefix.len().saturating_add(1);
    if let Some(owner) = funding.as_deref_mut() {
        let bytes = count.saturating_mul(std::mem::size_of::<Position<S::State>>());
        if let Err(stop) = owner.reserve(bytes) {
            return Ok(Err(stop));
        }
    }
    let state = match select_initial(system, payload.initial_state, ctx)? {
        Ok(state) => state,
        Err(stop) => return Ok(Err(stop)),
    };
    super::checkpoint(ctx)?;
    let state_key = state_key_of(system, &state, ctx)?;
    let mut positions = if let Some(owner) = funding.as_deref_mut() {
        if let Err(stop) = owner.reserve_state(system, &state, key_bytes(&state_key), ctx) {
            return Ok(Err(stop));
        }
        let mut positions = Vec::with_capacity(count);
        positions.push(Position { state, state_key });
        positions
    } else {
        vec![Position { state, state_key }]
    };
    for (index, step) in payload.prefix.iter().enumerate() {
        super::checkpoint(ctx)?;
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expanded = expand(system, &current.state, ctx);
        super::checkpoint(ctx)?;
        let expansion = match expanded? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop.into())),
        };
        if let Some(stop) = (rules.finding_stop)(&expansion.findings) {
            return Ok(Err(stop));
        }
        let mut enabled = false;
        let mut reached = None;
        let mut state_keys = Vec::new();
        for (transition, next) in expansion.successors {
            super::checkpoint(ctx)?;
            if !(rules.same_identity)(&transition, &step.transition) {
                continue;
            }
            enabled = true;
            let state_key = state_key_of(system, &next, ctx)?;
            if state_key == step.post_state {
                reached = Some((
                    Position {
                        state: next,
                        state_key,
                    },
                    transition,
                ));
                break;
            }
            // Alternative successors are retained only for a stale-key
            // diagnostic. Admit each growth before keeping another key.
            if let Some(owner) = funding.as_deref_mut() {
                let slots = if state_keys.len() == state_keys.capacity() {
                    state_keys.len().max(1)
                } else {
                    0
                };
                let bytes = slots
                    .saturating_mul(std::mem::size_of::<StateKey>())
                    .saturating_add(key_bytes(&state_key));
                if let Err(stop) = owner.reserve(bytes) {
                    return Ok(Err(stop));
                }
                state_keys.reserve_exact(slots);
            }
            state_keys.push(state_key);
        }
        if !enabled {
            let refusal = (rules.not_enabled)(index, &step.transition);
            return Err(refused(refusal));
        }
        let Some((mut next, replayed)) = reached else {
            // The transition identity is enabled at this pre-state, but none
            // of its replayed successors has the recorded key. This is a
            // stale post-state even when the subject can explain an absent
            // transition identity as a different refusal.
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached: state_keys,
            }));
        };
        let replayed = system
            .reported(replayed, &next.state)
            .map_err(|_| fault("a-replayed-step-reports"))?;
        if let Some(refusal) = (rules.result)(index, &step.transition, &replayed) {
            return Err(refused(refusal));
        }
        if let Some(owner) = funding.as_deref_mut() {
            if let Err(stop) = owner.reserve_state(system, &next.state, 0, ctx) {
                return Ok(Err(stop));
            }
            // Equality and result checks succeeded. Reuse the original key's
            // shared bytes instead of retaining or charging another copy.
            next.state_key = step.post_state.clone();
        }
        positions.push(next);
    }
    super::checkpoint(ctx)?;
    Ok(Ok(positions))
}

fn model_not_enabled(step: usize, transition: &ModelTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::NotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

/// The refusal of a protocol step that is not enabled.
fn protocol_not_enabled(step: usize, transition: &ProtocolTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::ProtocolNotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

#[implements("FR-217-AC-12")]
fn protocol_result(
    step: usize,
    recorded: &ProtocolTransition,
    replayed: &ProtocolTransition,
) -> Option<ModelTraceRefusal> {
    if recorded.finished_recovery_summary() != replayed.finished_recovery_summary() {
        return Some(ModelTraceRefusal::RecoverySummary { step });
    }
    match (recorded.send_record(), replayed.send_record()) {
        (Some(recorded), Some(replayed)) if recorded != replayed => {
            return Some(ModelTraceRefusal::SendRecord {
                step,
                recorded: Box::new(recorded.clone()),
                replayed: Box::new(replayed.clone()),
            })
        }
        _ => {}
    }
    (recorded.memory_component() != replayed.memory_component()).then(|| {
        ModelTraceRefusal::MemoryComponent {
            step,
            recorded: recorded.memory_component().cloned(),
            replayed: replayed.memory_component().cloned(),
        }
    })
}

pub(super) fn state_key_of<S: SubjectSystem>(
    system: &S,
    state: &S::State,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, ReplayRefusal> {
    SubjectSystem::canonical_state_key(system, state, ctx)
        .map_err(|error| super::key_refusal(ctx, error, "replayed-state-encodes"))
}

fn same_source_transition(left: &ModelTransition, right: &ModelTransition) -> bool {
    if left == right {
        return true;
    }
    match (
        fsl_replay_base::outcome::counterexample::task_source_transition_wire(left),
        fsl_replay_base::outcome::counterexample::task_source_transition_wire(right),
    ) {
        (Ok(left), Ok(right)) => left == right,
        _ => false,
    }
}
