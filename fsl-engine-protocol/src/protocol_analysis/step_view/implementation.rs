// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-578: read-only views of a linked protocol's steps for a
//! protocol-level refinement decided outside FSL.
//!
//! Both views explore the reachable graph under the one `fsl-eval`
//! protocol transition system, read through [`AbstractProtocolSystem`]: no
//! step rule is stated here. The exact view retains each concrete transition
//! and its binder record. The projected view exposes only the selected
//! channel observations and can lift a path by expanding the system again.
//!
//! A protocol the system steps only up to a bound is never a view: a
//! construct `fsl-eval` refuses to step, an `activation on each` clause and a
//! replicated role are returned as [`UnsteppedConstruct`]s with no steps, and
//! a state a method bound cut, or the caller's state limit, refuses the view.

use ix_trace_rs::implements;
use std::collections::VecDeque;

use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSystem, TerminalClass};
use fsl_eval::simulation::protocol::{ProtocolRefusal, ProtocolTransition, StepKind};

use fsl_engine_kernel::model_check::refinement_protocol_system::AbstractProtocolSystem;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{ExpansionFailure, StateKey, StateKeyError, StateKeyMap};
use fsl_replay_base::certificate::simulation::vocabulary::ProtocolCandidate;
use fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames;
use fsl_replay_base::refinement::vocabulary::ProtocolAssumptionFairness;

pub(super) mod projected;

pub(super) use fsl_replay_base::refinement::vocabulary::{
    ProtocolStep, ProtocolStepView, ProtocolSteps, StateIndex, StepViewRefusal, UnsteppedConstruct,
};

/// FR-578: the step view over the protocol subject `subject`, whose clause's
/// steps resolve to the linked package's nodes through `names`
/// (supplied by the analyzer), after the dynamic constructs
/// `unstepped` the linked package holds, exploring at most `max_states`
/// states. The linked-package entry is `fsl_analyze`'s
/// `protocol_analysis::protocol_step_view`.
///
/// # Errors
///
/// [`StepViewRefusal`] when the subject does not admit, an expansion stops,
/// a state is undetermined or cut, a step's node has no unique name, or the
/// protocol reaches more than `max_states` states.
#[implements("FR-578-AC-1")]
#[implements("FR-578-AC-2")]
#[implements("FR-578-AC-4")]
#[implements("FR-578-AC-7")]
pub(super) fn step_view_over(
    mut unstepped: Vec<UnsteppedConstruct>,
    names: &ArenaNames,
    subject: &ProtocolSubject<'_>,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolStepView, StepViewRefusal> {
    let Some(system) = open(subject, &mut unstepped, ctx)? else {
        return Ok(ProtocolStepView::Unsupported(unstepped));
    };
    let graph = explore(
        &system,
        names,
        max_states,
        |state, ctx| system.state_key(state, ctx).map(|(_, key)| key),
        std::convert::identity,
        ctx,
    )?;
    Ok(ProtocolStepView::Steps(ProtocolSteps {
        states: graph.index.len(),
        initial: graph.initial,
        final_states: graph.final_states,
        steps: graph.steps,
        assumptions: graph.assumptions,
    }))
}

#[implements("FR-578-AC-3", "FR-578-AC-8")]
fn open<'a>(
    subject: &ProtocolSubject<'a>,
    unstepped: &mut Vec<UnsteppedConstruct>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<AbstractProtocolSystem<'a>>, StepViewRefusal> {
    let model = ModelSystem::new(subject.model.simulation.clone(), ctx)
        .map_err(|failure| StepViewRefusal::Admission(Box::new(failure)))?;
    let system = match AbstractProtocolSystem::new(model, subject, ctx) {
        Ok(system) => system,
        Err(ProtocolRefusal::Unsupported(construct)) => {
            unstepped.push(UnsteppedConstruct::Construct(construct));
            return Ok(None);
        }
        Err(refusal)
            if refusal.code() == fsl_foundation::diagnostic::Code::UnsupportedConstruct =>
        {
            unstepped.push(UnsteppedConstruct::Refused(refusal));
            return Ok(None);
        }
        // A replicated role the subject gives no population is still the
        // dynamic construct, not a request fault.
        Err(_) if !unstepped.is_empty() => return Ok(None),
        Err(refusal) => return Err(StepViewRefusal::Protocol(refusal)),
    };
    Ok(unstepped.is_empty().then_some(system))
}

struct Exploration<E> {
    index: StateKeyMap<StateIndex>,
    initial: Vec<StateIndex>,
    final_states: Vec<StateIndex>,
    steps: Vec<E>,
    assumptions: Vec<ProtocolAssumptionFairness>,
}

#[implements("FR-578-AC-1", "FR-578-AC-2", "FR-578-AC-4", "FR-578-AC-8")]
fn explore<E>(
    system: &AbstractProtocolSystem<'_>,
    names: &ArenaNames,
    max_states: usize,
    key_of: impl Fn(&ProtocolCandidate, &EvalContext<'_>) -> Result<StateKey, StateKeyError>,
    project: impl Fn(ProtocolStep) -> E,
    ctx: &mut EvalContext<'_>,
) -> Result<Exploration<E>, StepViewRefusal> {
    let mut index = StateKeyMap::default();
    let mut pending = VecDeque::new();
    let mut admit = |state,
                     pending: &mut VecDeque<_>,
                     ctx: &EvalContext<'_>|
     -> Result<StateIndex, StepViewRefusal> {
        let key = key_of(&state, ctx).map_err(keyed)?;
        if let Some(found) = index.get(&key) {
            return Ok(*found);
        }
        if index.len() == max_states {
            return Err(StepViewRefusal::StateLimit { max_states });
        }
        let at = StateIndex(index.len());
        index.insert(key, at);
        pending.push_back((at, state));
        Ok(at)
    };
    let mut initial = Vec::new();
    let mut stream = system.initial();
    while let Some(state) = stream.next_with(ctx) {
        initial.push(admit(
            state.map_err(StepViewRefusal::Protocol)?,
            &mut pending,
            ctx,
        )?);
    }
    initial.sort();
    initial.dedup();
    let mut final_states = Vec::new();
    let mut steps = Vec::new();
    // States are expanded in discovery order, so the steps are appended in
    // ascending source index.
    while let Some((at, state)) = pending.pop_front() {
        let (successors, intended) = expand(system, &state, at, ctx)?;
        if intended {
            final_states.push(at);
        }
        for (transition, successor) in successors {
            let to = admit(successor, &mut pending, ctx)?;
            steps.push(project(step(system, names, at, to, transition)?));
        }
    }
    Ok(Exploration {
        index,
        initial,
        final_states,
        steps,
        assumptions: system.assumption_fairness()?,
    })
}

/// A state with no canonical key: its writer's refusal, or the route stop
/// met while keying it, carried as an expansion stop.
#[implements("FR-578-AC-1")]
fn keyed(error: StateKeyError) -> StepViewRefusal {
    match error {
        StateKeyError::Encoding(refusal) => StepViewRefusal::Encoding(refusal),
        StateKeyError::Stopped(stop) => {
            StepViewRefusal::Stopped(ExpansionFailure::Stopped(stop))
        }
        StateKeyError::NotAStop(_) => StepViewRefusal::Fault,
    }
}

type Successors = Vec<(ProtocolTransition, ProtocolCandidate)>;

#[implements(
    "FR-578-AC-2",
    "FR-578-AC-7",
    "FR-578-AC-8",
    "FR-578-AC-9",
    "FR-578-AC-10"
)]
fn expand(
    system: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    at: StateIndex,
    ctx: &mut EvalContext<'_>,
) -> Result<(Successors, bool), StepViewRefusal> {
    let ((expansion, terminal), cut) = system
        .successors_cut_and_terminal(state, ctx)?
        .ok_or(StepViewRefusal::Fault)?;
    if cut.memory || cut.instances {
        return Err(StepViewRefusal::Cut(at));
    }
    if expansion.findings.iter().any(undetermined) {
        return Err(StepViewRefusal::Undetermined(at));
    }
    let intended = match terminal {
        TerminalClass::Intended => true,
        TerminalClass::NotTerminal | TerminalClass::Deadlocked => false,
        TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. } => {
            return Err(StepViewRefusal::Undetermined(at))
        }
    };
    Ok((expansion.successors, intended))
}

/// Whether `finding` leaves its state's behaviour undetermined: an
/// undecided evaluation, or a weak-access shape `fsl-eval` reports with no
/// successor. A violated invariant is decided and leaves the state served.
fn undetermined(finding: &ModelFinding) -> bool {
    match finding {
        ModelFinding::InvariantUndetermined { .. }
        | ModelFinding::ProtocolExpressionUndetermined { .. }
        | ModelFinding::ContractUndetermined { .. }
        | ModelFinding::WeakAccessShape(_) => true,
        ModelFinding::InvariantViolated { .. }
        | ModelFinding::WeakAccessDeferred { .. }
        | ModelFinding::WeakAccessShared { .. } => false,
    }
}

#[implements(
    "FR-578-AC-1",
    "FR-578-AC-7",
    "FR-578-AC-8",
    "FR-578-AC-9",
    "FR-578-AC-10"
)]
fn step(
    system: &AbstractProtocolSystem<'_>,
    names: &ArenaNames,
    from: StateIndex,
    to: StateIndex,
    transition: ProtocolTransition,
) -> Result<ProtocolStep, StepViewRefusal> {
    let unnamed = |what: &str| StepViewRefusal::UnnamedNode(what.to_owned());
    // A `finish` step names the clause's `finish` member, not a control.
    let node = match (transition.kind(), transition.node()) {
        (StepKind::Finish, _) => Some(names.finish().clone()),
        (_, Some(path)) => {
            let name = path.rsplit('/').next().unwrap_or(path);
            Some(
                names
                    .control_members()
                    .get(name)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| unnamed(path))?
                    .clone(),
            )
        }
        (_, None) => None,
    };
    let channel = match transition.kind() {
        StepKind::Send => transition.send_record().map(|record| record.channel()),
        StepKind::Receive => transition.received().map(|(channel, _, _)| channel),
        _ => None,
    };
    let channel = match channel {
        Some(qualified) => {
            let name = qualified.rsplit("::").next().unwrap_or(qualified);
            Some(
                names
                    .channel_members()
                    .get(name)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| unnamed(qualified))?
                    .clone(),
            )
        }
        None => None,
    };
    Ok(ProtocolStep {
        from,
        to,
        kind: transition.kind(),
        node,
        channel,
        record: system.binder_record_bytes(&transition)?,
        transition,
    })
}
